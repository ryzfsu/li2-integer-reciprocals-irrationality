/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G025.Coordinates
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
def q11EdgeS004G025082P05U : Rat := ((3341400655603470828517 : Rat) / 2975126165037582102500)
def q11EdgeS004G025082P05LogArgument : Rat := ((17393981146451265428024994998140994420419289 : Rat) / 8851375697891230217968336239428320506250000)
def q11EdgeS004G025082P05AtanArgument : Rat := ((3341400655603470828517 : Rat) / 2495801034775000000000)
theorem q11EdgeS004G025082P05U_exact : q11EdgeS004G025082X - pinnedEdge 5 = q11EdgeS004G025082P05U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 32 - (28 : Int) * 5950252330075164205000) * (2975126165037582102500 : Int) = (3341400655603470828517 : Int) * 5950252330075164205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G025082X - pinnedEdge 5) = N3.frac (3341400655603470828517) (2975126165037582102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082P05U = N3.frac (3341400655603470828517) (2975126165037582102500) := rfl
  have hInt9 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3341400655603470828517 : Int) * 2975126165037582102500 = (3341400655603470828517 : Int) * 2975126165037582102500 := rfl
  have hBridge12 : (q11EdgeS004G025082X - pinnedEdge 5) = q11EdgeS004G025082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082P05LogArgument_exact : q11EdgeS004G025082P05U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082P05LogArgument := by
  have hBridge1 : q11EdgeS004G025082P05U = N3.frac (3341400655603470828517) (2975126165037582102500) := rfl
  have hInt2 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3341400655603470828517 : Int) * (3341400655603470828517 : Int) * (8851375697891230217968336239428320506250000 : Int) = (11164958341267304668724369998140994420419289 : Int) * 2975126165037582102500 * 2975126165037582102500 := rfl
  have hBridge6 : (q11EdgeS004G025082P05U * q11EdgeS004G025082P05U) = N3.frac (11164958341267304668724369998140994420419289) (8851375697891230217968336239428320506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05U ^ 2) = (q11EdgeS004G025082P05U * q11EdgeS004G025082P05U) := pow_two q11EdgeS004G025082P05U
  have hBridge8 : (q11EdgeS004G025082P05U ^ 2) = N3.frac (11164958341267304668724369998140994420419289) (8851375697891230217968336239428320506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt10 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998320413910000000 : Int) * (998320413910000000 : Int) * (1416220111662596834874933798308531281 : Int) = (996643648829433721488100000000000000 : Int) * 1190050466015032841 * 1190050466015032841 := rfl
  have hBridge14 : (q11EdgeS004G025082Y * q11EdgeS004G025082Y) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G025082Y ^ 2) = (q11EdgeS004G025082Y * q11EdgeS004G025082Y) := pow_two q11EdgeS004G025082Y
  have hBridge16 : (q11EdgeS004G025082Y ^ 2) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := hBridge15.trans hBridge14
  have hInt17 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11164958341267304668724369998140994420419289 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 8851375697891230217968336239428320506250000) * (8851375697891230217968336239428320506250000 : Int) = (17393981146451265428024994998140994420419289 : Int) * 8851375697891230217968336239428320506250000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082P05U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (17393981146451265428024994998140994420419289) (8851375697891230217968336239428320506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082P05LogArgument = N3.frac (17393981146451265428024994998140994420419289) (8851375697891230217968336239428320506250000) := rfl
  have hInt23 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17393981146451265428024994998140994420419289 : Int) * 8851375697891230217968336239428320506250000 = (17393981146451265428024994998140994420419289 : Int) * 8851375697891230217968336239428320506250000 := rfl
  have hBridge26 : ((q11EdgeS004G025082P05U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082P05AtanArgument_exact : q11EdgeS004G025082P05U / q11EdgeS004G025082Y = q11EdgeS004G025082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G025082P05U = N3.frac (3341400655603470828517) (2975126165037582102500) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2495801034775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3341400655603470828517 : Int) * 1190050466015032841 * (2495801034775000000000 : Int) = (3341400655603470828517 : Int) * 2975126165037582102500 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082P05U / q11EdgeS004G025082Y) = N3.frac (3341400655603470828517) (2495801034775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082P05AtanArgument = N3.frac (3341400655603470828517) (2495801034775000000000) := rfl
  have hInt10 : (2495801034775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2495801034775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3341400655603470828517 : Int) * 2495801034775000000000 = (3341400655603470828517 : Int) * 2495801034775000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082P05U / q11EdgeS004G025082Y) = q11EdgeS004G025082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082P05LogK : Int := 1
def q11EdgeS004G025082P05LogDown : Rat := ((1080334016801 : Rat) / 1099511627776)
def q11EdgeS004G025082P05LogUp : Rat := ((540167008401 : Rat) / 549755813888)
def q11EdgeS004G025082P05LogY : Rat := ((-19177610975 : Rat) / 2179845644577)
theorem q11EdgeS004G025082P05LogK_exact : logRed q11EdgeS004G025082P05LogArgument = q11EdgeS004G025082P05LogK := by
  have hBridge1 : q11EdgeS004G025082P05LogArgument = N3.frac (17393981146451265428024994998140994420419289) (8851375697891230217968336239428320506250000) := rfl
  have hInt2 : (8851375697891230217968336239428320506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3973798224508121574277211928821188848427609 : Int) * 17393981146451265428024994998140994420419289 + (-7808974983782815819010336334778544349881383 : Int) * 8851375697891230217968336239428320506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082P05LogArgument.num = (17393981146451265428024994998140994420419289 : Int) ∧ q11EdgeS004G025082P05LogArgument.den = (8851375697891230217968336239428320506250000 : Nat) := N3.canonical hInt2 (3973798224508121574277211928821188848427609) (-7808974983782815819010336334778544349881383) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 17393981146451265428024994998140994420419289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (17393981146451265428024994998140994420419289 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 17393981146451265428024994998140994420419289 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8851375697891230217968336239428320506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (8851375697891230217968336239428320506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 8851375697891230217968336239428320506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17702751395782460435936672478856641012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17393981146451265428024994998140994420419289 : Int) * 1 * (17702751395782460435936672478856641012500000 : Int) = (17393981146451265428024994998140994420419289 : Int) * 8851375697891230217968336239428320506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082P05LogArgument / pow2z (1 : Int)) = N3.frac (17393981146451265428024994998140994420419289) (17702751395782460435936672478856641012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (17702751395782460435936672478856641012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17702751395782460435936672478856641012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (17393981146451265428024994998140994420419289 : Int) * 3 ≤ (4 : Int) * 17702751395782460435936672478856641012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18629062143776045459671704921003580788742133 rfl
  have hBridge42 : (q11EdgeS004G025082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (17702751395782460435936672478856641012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17702751395782460435936672478856641012499999 rfl
  have hInt45 : (2 : Int) * 17702751395782460435936672478856641012500000 ≤ (17393981146451265428024994998140994420419289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16776440647788875412201640036709701236257867 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G025082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17393981146451265428024994998140994420419289 : Int) - (Nat.log2 8851375697891230217968336239428320506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G025082P05LogDown_exact : rdn (q11EdgeS004G025082P05LogArgument / pow2z q11EdgeS004G025082P05LogK) = q11EdgeS004G025082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G025082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P05LogArgument = N3.frac (17393981146451265428024994998140994420419289) (8851375697891230217968336239428320506250000) := rfl
  have hInt10 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17702751395782460435936672478856641012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17393981146451265428024994998140994420419289 : Int) * 1 * (17702751395782460435936672478856641012500000 : Int) = (17393981146451265428024994998140994420419289 : Int) * 8851375697891230217968336239428320506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P05LogArgument / pow2z q11EdgeS004G025082P05LogK) = N3.frac (17393981146451265428024994998140994420419289) (17702751395782460435936672478856641012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17702751395782460435936672478856641012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1080334016801 : Int) * 17702751395782460435936672478856641012500000 ≤ (17393981146451265428024994998140994420419289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4510683484468709275118140281945489806071264 rfl
  have hInt18 : (17393981146451265428024994998140994420419289 : Int) * 1099511627776 < ((1080334016801 : Int)+1) * 17702751395782460435936672478856641012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13192067911313751160818532196911151206428735 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082P05LogArgument / pow2z q11EdgeS004G025082P05LogK)) = N3.frac (1080334016801) 1099511627776 := root129_rdn_cert (1080334016801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P05LogDown = N3.frac (1080334016801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080334016801 : Int) * 1099511627776 = (1080334016801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082P05LogArgument / pow2z q11EdgeS004G025082P05LogK)) = q11EdgeS004G025082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P05LogUp_exact : rup (q11EdgeS004G025082P05LogArgument / pow2z q11EdgeS004G025082P05LogK) = q11EdgeS004G025082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G025082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P05LogArgument = N3.frac (17393981146451265428024994998140994420419289) (8851375697891230217968336239428320506250000) := rfl
  have hInt10 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17702751395782460435936672478856641012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17393981146451265428024994998140994420419289 : Int) * 1 * (17702751395782460435936672478856641012500000 : Int) = (17393981146451265428024994998140994420419289 : Int) * 8851375697891230217968336239428320506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P05LogArgument / pow2z q11EdgeS004G025082P05LogK) = N3.frac (17393981146451265428024994998140994420419289) (17702751395782460435936672478856641012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17702751395782460435936672478856641012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1080334016802 : Int)-1) * 17702751395782460435936672478856641012500000 < (17393981146451265428024994998140994420419289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4510683484468709275118140281945489806071263 rfl
  have hInt18 : (17393981146451265428024994998140994420419289 : Int) * 1099511627776 ≤ (1080334016802 : Int) * 17702751395782460435936672478856641012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13192067911313751160818532196911151206428736 rfl
  have hBridge19 : (rup (q11EdgeS004G025082P05LogArgument / pow2z q11EdgeS004G025082P05LogK)) = N3.frac (1080334016802) 1099511627776 := root129_rup_cert (1080334016802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P05LogUp = N3.frac (540167008401) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080334016802 : Int) * 549755813888 = (540167008401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082P05LogArgument / pow2z q11EdgeS004G025082P05LogK)) = q11EdgeS004G025082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P05LogY_exact : logCoordinate q11EdgeS004G025082P05LogDown = q11EdgeS004G025082P05LogY := by
  have hBridge1 : q11EdgeS004G025082P05LogDown = N3.frac (1080334016801) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1080334016801 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-19177610975 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082P05LogDown - (1 : Rat)) = N3.frac (-19177610975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1080334016801 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2179845644577 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082P05LogDown + (1 : Rat)) = N3.frac (2179845644577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-19177610975 : Int) * 1099511627776 * (2179845644577 : Int) = (-19177610975 : Int) * 1099511627776 * (2179845644577 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082P05LogDown - (1 : Rat)) / (q11EdgeS004G025082P05LogDown + (1 : Rat))) = N3.frac (-19177610975) (2179845644577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082P05LogDown = ((q11EdgeS004G025082P05LogDown - (1 : Rat)) / (q11EdgeS004G025082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082P05LogDown = N3.frac (-19177610975) (2179845644577) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt23 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-19177610975 : Int) * 2179845644577 = (-19177610975 : Int) * 2179845644577 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082P05LogDown = q11EdgeS004G025082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082P05LogH0 : Rat := ((20726064374586400106200378846976027066130816742456386630528070791358796448573950766771411520726719768590638176261219481789372 : Rat) / 20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997)
def q11EdgeS004G025082P05LogH1 : Rat := ((1453962038463060883338138858278620495885680818902547346818105295523028121288026587679151909375559831 : Rat) / 4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493)
def q11EdgeS004G025082P05LogH2 : Rat := ((917966177188081004645553326982669251372713378034675155712041513224232100192 : Rat) / 4589577134621951925338316782831315522641118703463329928160441488486136766585)
def q11EdgeS004G025082P05LogH3 : Rat := ((27598106718187452170661729126074134109847271989439 : Rat) / 193175117240828553824724281835531986561579429553573)
def q11EdgeS004G025082P05LogH4 : Rat := ((645337128430356279859924 : Rat) / 5807666375110498078288691)
def q11EdgeS004G025082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P05LogP1 : Rat := ((367780762708440450625 : Rat) / 4751727034181316609508929)
def q11EdgeS004G025082P05LogP2 : Rat := ((135262689418402182026859624581753062890625 : Rat) / 22578909807369571226266474500256985442262530727041)
def q11EdgeS004G025082P05LogP3 : Rat := ((49747015080294851972623398198302781058063452182958340087890625 : Rat) / 107288816134019655397519093624628155074727450210831089229724606224351249089)
def q11EdgeS004G025082P05LogP4 : Rat := ((18295995148699129623901392017754214307278178011164168086117707432623486480712890625 : Rat) / 509807168089329808019402817069619850936701806112059191506018842450512642422923347856884676048615681)
def q11EdgeS004G025082P05LogP5 : Rat := ((6728915050298492249592452642452351398264644039258576893266561581045801977332979805639991855621337890625 : Rat) / 2422464502829487082929132304526702960660593639478650899933111667479444842036978999426595832096533132950675129719891658915649)
def q11EdgeS004G025082P05LogP6 : Rat := ((2474765509399083417457014812349386468563452092094730591018735092558925222845030452235180351515830379591245710849761962890625 : Rat) / 11510890067439476314616933817628775121455958800586864796763868271519797153436739843044957982758102371406893940997285132821496497490250835794523329921)
theorem q11EdgeS004G025082P05LogH6_exact : hsum (q11EdgeS004G025082P05LogY ^ 2) 6 0 = q11EdgeS004G025082P05LogH6 := by
  have hBridge1 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt2 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge6 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge8 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082P05LogH5_exact : hsum (q11EdgeS004G025082P05LogY ^ 2) 5 1 = q11EdgeS004G025082P05LogH5 := by
  have hBridge1 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt2 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge6 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge8 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (367780762708440450625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4751727034181316609508929 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH6)) = q11EdgeS004G025082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P05LogY ^ 2) 5 0 q11EdgeS004G025082P05LogH6 q11EdgeS004G025082P05LogH5 q11EdgeS004G025082P05LogH6_exact hBridge32
theorem q11EdgeS004G025082P05LogH4_exact : hsum (q11EdgeS004G025082P05LogY ^ 2) 4 2 = q11EdgeS004G025082P05LogH4 := by
  have hBridge1 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt2 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge6 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge8 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P05LogH4 = N3.frac (645337128430356279859924) (5807666375110498078288691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52268997375994482704598219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (367780762708440450625 : Int) * (1 : Int) * (52268997375994482704598219 : Int) = (367780762708440450625 : Int) * 4751727034181316609508929 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH5) = N3.frac (367780762708440450625) (52268997375994482704598219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52268997375994482704598219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5807666375110498078288691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52268997375994482704598219 + (367780762708440450625 : Int) * 9) * (5807666375110498078288691 : Int) = (645337128430356279859924 : Int) * 9 * 52268997375994482704598219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH5)) = N3.frac (645337128430356279859924) (5807666375110498078288691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5807666375110498078288691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5807666375110498078288691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (645337128430356279859924 : Int) * 5807666375110498078288691 = (645337128430356279859924 : Int) * 5807666375110498078288691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH5)) = q11EdgeS004G025082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P05LogY ^ 2) 4 1 q11EdgeS004G025082P05LogH5 q11EdgeS004G025082P05LogH4 q11EdgeS004G025082P05LogH5_exact hBridge32
theorem q11EdgeS004G025082P05LogH3_exact : hsum (q11EdgeS004G025082P05LogY ^ 2) 3 3 = q11EdgeS004G025082P05LogH3 := by
  have hBridge1 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt2 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge6 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge8 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P05LogH3 = N3.frac (27598106718187452170661729126074134109847271989439) (193175117240828553824724281835531986561579429553573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P05LogH4 = N3.frac (645337128430356279859924) (5807666375110498078288691) := rfl
  have hInt19 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5807666375110498078288691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27596445320118364832103468833647426651654204221939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (367780762708440450625 : Int) * (645337128430356279859924 : Int) * (27596445320118364832103468833647426651654204221939 : Int) = (237342581298191222608613203815351170438252500 : Int) * 4751727034181316609508929 * 5807666375110498078288691 := rfl
  have hBridge23 : ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH4) = N3.frac (237342581298191222608613203815351170438252500) (27596445320118364832103468833647426651654204221939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27596445320118364832103468833647426651654204221939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (193175117240828553824724281835531986561579429553573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27596445320118364832103468833647426651654204221939 + (237342581298191222608613203815351170438252500 : Int) * 7) * (193175117240828553824724281835531986561579429553573 : Int) = (27598106718187452170661729126074134109847271989439 : Int) * 7 * 27596445320118364832103468833647426651654204221939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH4)) = N3.frac (27598106718187452170661729126074134109847271989439) (193175117240828553824724281835531986561579429553573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (193175117240828553824724281835531986561579429553573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (193175117240828553824724281835531986561579429553573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27598106718187452170661729126074134109847271989439 : Int) * 193175117240828553824724281835531986561579429553573 = (27598106718187452170661729126074134109847271989439 : Int) * 193175117240828553824724281835531986561579429553573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH4)) = q11EdgeS004G025082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P05LogY ^ 2) 3 2 q11EdgeS004G025082P05LogH4 q11EdgeS004G025082P05LogH3 q11EdgeS004G025082P05LogH4_exact hBridge32
theorem q11EdgeS004G025082P05LogH2_exact : hsum (q11EdgeS004G025082P05LogY ^ 2) 2 4 = q11EdgeS004G025082P05LogH2 := by
  have hBridge1 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt2 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge6 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge8 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P05LogH2 = N3.frac (917966177188081004645553326982669251372713378034675155712041513224232100192) (4589577134621951925338316782831315522641118703463329928160441488486136766585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P05LogH3 = N3.frac (27598106718187452170661729126074134109847271989439) (193175117240828553824724281835531986561579429553573) := rfl
  have hInt19 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (193175117240828553824724281835531986561579429553573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (917915426924390385067663356566263104528223740692665985632088297697227353317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (367780762708440450625 : Int) * (27598106718187452170661729126074134109847271989439 : Int) * (917915426924390385067663356566263104528223740692665985632088297697227353317 : Int) = (10150052738123915577994083281229368897927468401834015990643105400949375 : Int) * 4751727034181316609508929 * 193175117240828553824724281835531986561579429553573 := rfl
  have hBridge23 : ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH3) = N3.frac (10150052738123915577994083281229368897927468401834015990643105400949375) (917915426924390385067663356566263104528223740692665985632088297697227353317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (917915426924390385067663356566263104528223740692665985632088297697227353317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4589577134621951925338316782831315522641118703463329928160441488486136766585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 917915426924390385067663356566263104528223740692665985632088297697227353317 + (10150052738123915577994083281229368897927468401834015990643105400949375 : Int) * 5) * (4589577134621951925338316782831315522641118703463329928160441488486136766585 : Int) = (917966177188081004645553326982669251372713378034675155712041513224232100192 : Int) * 5 * 917915426924390385067663356566263104528223740692665985632088297697227353317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH3)) = N3.frac (917966177188081004645553326982669251372713378034675155712041513224232100192) (4589577134621951925338316782831315522641118703463329928160441488486136766585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4589577134621951925338316782831315522641118703463329928160441488486136766585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4589577134621951925338316782831315522641118703463329928160441488486136766585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (917966177188081004645553326982669251372713378034675155712041513224232100192 : Int) * 4589577134621951925338316782831315522641118703463329928160441488486136766585 = (917966177188081004645553326982669251372713378034675155712041513224232100192 : Int) * 4589577134621951925338316782831315522641118703463329928160441488486136766585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH3)) = q11EdgeS004G025082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P05LogY ^ 2) 2 3 q11EdgeS004G025082P05LogH3 q11EdgeS004G025082P05LogH2 q11EdgeS004G025082P05LogH3_exact hBridge32
theorem q11EdgeS004G025082P05LogH1_exact : hsum (q11EdgeS004G025082P05LogY ^ 2) 1 5 = q11EdgeS004G025082P05LogH1 := by
  have hBridge1 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt2 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge6 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge8 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P05LogH1 = N3.frac (1453962038463060883338138858278620495885680818902547346818105295523028121288026587679151909375559831) (4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P05LogH2 = N3.frac (917966177188081004645553326982669251372713378034675155712041513224232100192) (4589577134621951925338316782831315522641118703463329928160441488486136766585) := rfl
  have hInt19 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4589577134621951925338316782831315522641118703463329928160441488486136766585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (367780762708440450625 : Int) * (917966177188081004645553326982669251372713378034675155712041513224232100192 : Int) * (4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 : Int) = (67522060157356764286379968963883955086779249637800671310818904899474378208151198406722125804000 : Int) * 4751727034181316609508929 * 4589577134621951925338316782831315522641118703463329928160441488486136766585 := rfl
  have hBridge23 : ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH2) = N3.frac (67522060157356764286379968963883955086779249637800671310818904899474378208151198406722125804000) (4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 + (67522060157356764286379968963883955086779249637800671310818904899474378208151198406722125804000 : Int) * 3) * (4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 : Int) = (1453962038463060883338138858278620495885680818902547346818105295523028121288026587679151909375559831 : Int) * 3 * 4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH2)) = N3.frac (1453962038463060883338138858278620495885680818902547346818105295523028121288026587679151909375559831) (4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1453962038463060883338138858278620495885680818902547346818105295523028121288026587679151909375559831 : Int) * 4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 = (1453962038463060883338138858278620495885680818902547346818105295523028121288026587679151909375559831 : Int) * 4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH2)) = q11EdgeS004G025082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P05LogY ^ 2) 1 4 q11EdgeS004G025082P05LogH2 q11EdgeS004G025082P05LogH1 q11EdgeS004G025082P05LogH2_exact hBridge32
theorem q11EdgeS004G025082P05LogH0_exact : hsum (q11EdgeS004G025082P05LogY ^ 2) 0 6 = q11EdgeS004G025082P05LogH0 := by
  have hBridge1 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt2 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge6 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge8 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P05LogH0 = N3.frac (20726064374586400106200378846976027066130816742456386630528070791358796448573950766771411520726719768590638176261219481789372) (20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P05LogH1 = N3.frac (1453962038463060883338138858278620495885680818902547346818105295523028121288026587679151909375559831) (4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493) := rfl
  have hInt19 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (367780762708440450625 : Int) * (1453962038463060883338138858278620495885680818902547346818105295523028121288026587679151909375559831 : Int) * (20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 : Int) = (534739267455063362246908247568402701293382472373375544782080701323911146463771677202735011936297790417621991035288844375 : Int) * 4751727034181316609508929 * 4361683549208710579721557434928969835791782118958728638440383429854385940729455309442235561749267493 := rfl
  have hBridge23 : ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH1) = N3.frac (534739267455063362246908247568402701293382472373375544782080701323911146463771677202735011936297790417621991035288844375) (20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 + (534739267455063362246908247568402701293382472373375544782080701323911146463771677202735011936297790417621991035288844375 : Int) * 1) * (20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 : Int) = (20726064374586400106200378846976027066130816742456386630528070791358796448573950766771411520726719768590638176261219481789372 : Int) * 1 * 20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH1)) = N3.frac (20726064374586400106200378846976027066130816742456386630528070791358796448573950766771411520726719768590638176261219481789372) (20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20726064374586400106200378846976027066130816742456386630528070791358796448573950766771411520726719768590638176261219481789372 : Int) * 20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 = (20726064374586400106200378846976027066130816742456386630528070791358796448573950766771411520726719768590638176261219481789372 : Int) * 20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P05LogY ^ 2) * q11EdgeS004G025082P05LogH1)) = q11EdgeS004G025082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P05LogY ^ 2) 0 5 q11EdgeS004G025082P05LogH1 q11EdgeS004G025082P05LogH0 q11EdgeS004G025082P05LogH1_exact hBridge32
theorem q11EdgeS004G025082P05LogP0_exact : (q11EdgeS004G025082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P05LogP0 := by
  have hBridge1 : q11EdgeS004G025082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082P05LogP1_exact : (q11EdgeS004G025082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P05LogP1 := by
  have hBridge1 : q11EdgeS004G025082P05LogP1 = N3.frac (367780762708440450625) (4751727034181316609508929) := rfl
  have hBridge2 : q11EdgeS004G025082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt4 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge8 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge10 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (367780762708440450625 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 1 * 4751727034181316609508929 := rfl
  have hBridge15 : (q11EdgeS004G025082P05LogP0 * (q11EdgeS004G025082P05LogY ^ 2)) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (367780762708440450625 : Int) * 4751727034181316609508929 = (367780762708440450625 : Int) * 4751727034181316609508929 := rfl
  have hBridge19 : (q11EdgeS004G025082P05LogP0 * (q11EdgeS004G025082P05LogY ^ 2)) = q11EdgeS004G025082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P05LogY ^ 2) 0 q11EdgeS004G025082P05LogP0 q11EdgeS004G025082P05LogP1 q11EdgeS004G025082P05LogP0_exact hBridge19
theorem q11EdgeS004G025082P05LogP2_exact : (q11EdgeS004G025082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P05LogP2 := by
  have hBridge1 : q11EdgeS004G025082P05LogP2 = N3.frac (135262689418402182026859624581753062890625) (22578909807369571226266474500256985442262530727041) := rfl
  have hBridge2 : q11EdgeS004G025082P05LogP1 = N3.frac (367780762708440450625) (4751727034181316609508929) := rfl
  have hBridge3 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt4 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge8 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge10 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge9.trans hBridge8
  have hInt11 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22578909807369571226266474500256985442262530727041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (367780762708440450625 : Int) * (367780762708440450625 : Int) * (22578909807369571226266474500256985442262530727041 : Int) = (135262689418402182026859624581753062890625 : Int) * 4751727034181316609508929 * 4751727034181316609508929 := rfl
  have hBridge15 : (q11EdgeS004G025082P05LogP1 * (q11EdgeS004G025082P05LogY ^ 2)) = N3.frac (135262689418402182026859624581753062890625) (22578909807369571226266474500256985442262530727041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22578909807369571226266474500256985442262530727041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22578909807369571226266474500256985442262530727041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135262689418402182026859624581753062890625 : Int) * 22578909807369571226266474500256985442262530727041 = (135262689418402182026859624581753062890625 : Int) * 22578909807369571226266474500256985442262530727041 := rfl
  have hBridge19 : (q11EdgeS004G025082P05LogP1 * (q11EdgeS004G025082P05LogY ^ 2)) = q11EdgeS004G025082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P05LogY ^ 2) 1 q11EdgeS004G025082P05LogP1 q11EdgeS004G025082P05LogP2 q11EdgeS004G025082P05LogP1_exact hBridge19
theorem q11EdgeS004G025082P05LogP3_exact : (q11EdgeS004G025082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P05LogP3 := by
  have hBridge1 : q11EdgeS004G025082P05LogP3 = N3.frac (49747015080294851972623398198302781058063452182958340087890625) (107288816134019655397519093624628155074727450210831089229724606224351249089) := rfl
  have hBridge2 : q11EdgeS004G025082P05LogP2 = N3.frac (135262689418402182026859624581753062890625) (22578909807369571226266474500256985442262530727041) := rfl
  have hBridge3 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt4 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge8 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge10 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge9.trans hBridge8
  have hInt11 : (22578909807369571226266474500256985442262530727041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107288816134019655397519093624628155074727450210831089229724606224351249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135262689418402182026859624581753062890625 : Int) * (367780762708440450625 : Int) * (107288816134019655397519093624628155074727450210831089229724606224351249089 : Int) = (49747015080294851972623398198302781058063452182958340087890625 : Int) * 22578909807369571226266474500256985442262530727041 * 4751727034181316609508929 := rfl
  have hBridge15 : (q11EdgeS004G025082P05LogP2 * (q11EdgeS004G025082P05LogY ^ 2)) = N3.frac (49747015080294851972623398198302781058063452182958340087890625) (107288816134019655397519093624628155074727450210831089229724606224351249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107288816134019655397519093624628155074727450210831089229724606224351249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107288816134019655397519093624628155074727450210831089229724606224351249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49747015080294851972623398198302781058063452182958340087890625 : Int) * 107288816134019655397519093624628155074727450210831089229724606224351249089 = (49747015080294851972623398198302781058063452182958340087890625 : Int) * 107288816134019655397519093624628155074727450210831089229724606224351249089 := rfl
  have hBridge19 : (q11EdgeS004G025082P05LogP2 * (q11EdgeS004G025082P05LogY ^ 2)) = q11EdgeS004G025082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P05LogY ^ 2) 2 q11EdgeS004G025082P05LogP2 q11EdgeS004G025082P05LogP3 q11EdgeS004G025082P05LogP2_exact hBridge19
theorem q11EdgeS004G025082P05LogP4_exact : (q11EdgeS004G025082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P05LogP4 := by
  have hBridge1 : q11EdgeS004G025082P05LogP4 = N3.frac (18295995148699129623901392017754214307278178011164168086117707432623486480712890625) (509807168089329808019402817069619850936701806112059191506018842450512642422923347856884676048615681) := rfl
  have hBridge2 : q11EdgeS004G025082P05LogP3 = N3.frac (49747015080294851972623398198302781058063452182958340087890625) (107288816134019655397519093624628155074727450210831089229724606224351249089) := rfl
  have hBridge3 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt4 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge8 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge10 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge9.trans hBridge8
  have hInt11 : (107288816134019655397519093624628155074727450210831089229724606224351249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (509807168089329808019402817069619850936701806112059191506018842450512642422923347856884676048615681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49747015080294851972623398198302781058063452182958340087890625 : Int) * (367780762708440450625 : Int) * (509807168089329808019402817069619850936701806112059191506018842450512642422923347856884676048615681 : Int) = (18295995148699129623901392017754214307278178011164168086117707432623486480712890625 : Int) * 107288816134019655397519093624628155074727450210831089229724606224351249089 * 4751727034181316609508929 := rfl
  have hBridge15 : (q11EdgeS004G025082P05LogP3 * (q11EdgeS004G025082P05LogY ^ 2)) = N3.frac (18295995148699129623901392017754214307278178011164168086117707432623486480712890625) (509807168089329808019402817069619850936701806112059191506018842450512642422923347856884676048615681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (509807168089329808019402817069619850936701806112059191506018842450512642422923347856884676048615681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (509807168089329808019402817069619850936701806112059191506018842450512642422923347856884676048615681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18295995148699129623901392017754214307278178011164168086117707432623486480712890625 : Int) * 509807168089329808019402817069619850936701806112059191506018842450512642422923347856884676048615681 = (18295995148699129623901392017754214307278178011164168086117707432623486480712890625 : Int) * 509807168089329808019402817069619850936701806112059191506018842450512642422923347856884676048615681 := rfl
  have hBridge19 : (q11EdgeS004G025082P05LogP3 * (q11EdgeS004G025082P05LogY ^ 2)) = q11EdgeS004G025082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P05LogY ^ 2) 3 q11EdgeS004G025082P05LogP3 q11EdgeS004G025082P05LogP4 q11EdgeS004G025082P05LogP3_exact hBridge19
theorem q11EdgeS004G025082P05LogP5_exact : (q11EdgeS004G025082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P05LogP5 := by
  have hBridge1 : q11EdgeS004G025082P05LogP5 = N3.frac (6728915050298492249592452642452351398264644039258576893266561581045801977332979805639991855621337890625) (2422464502829487082929132304526702960660593639478650899933111667479444842036978999426595832096533132950675129719891658915649) := rfl
  have hBridge2 : q11EdgeS004G025082P05LogP4 = N3.frac (18295995148699129623901392017754214307278178011164168086117707432623486480712890625) (509807168089329808019402817069619850936701806112059191506018842450512642422923347856884676048615681) := rfl
  have hBridge3 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt4 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge8 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge10 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge9.trans hBridge8
  have hInt11 : (509807168089329808019402817069619850936701806112059191506018842450512642422923347856884676048615681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2422464502829487082929132304526702960660593639478650899933111667479444842036978999426595832096533132950675129719891658915649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18295995148699129623901392017754214307278178011164168086117707432623486480712890625 : Int) * (367780762708440450625 : Int) * (2422464502829487082929132304526702960660593639478650899933111667479444842036978999426595832096533132950675129719891658915649 : Int) = (6728915050298492249592452642452351398264644039258576893266561581045801977332979805639991855621337890625 : Int) * 509807168089329808019402817069619850936701806112059191506018842450512642422923347856884676048615681 * 4751727034181316609508929 := rfl
  have hBridge15 : (q11EdgeS004G025082P05LogP4 * (q11EdgeS004G025082P05LogY ^ 2)) = N3.frac (6728915050298492249592452642452351398264644039258576893266561581045801977332979805639991855621337890625) (2422464502829487082929132304526702960660593639478650899933111667479444842036978999426595832096533132950675129719891658915649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2422464502829487082929132304526702960660593639478650899933111667479444842036978999426595832096533132950675129719891658915649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2422464502829487082929132304526702960660593639478650899933111667479444842036978999426595832096533132950675129719891658915649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6728915050298492249592452642452351398264644039258576893266561581045801977332979805639991855621337890625 : Int) * 2422464502829487082929132304526702960660593639478650899933111667479444842036978999426595832096533132950675129719891658915649 = (6728915050298492249592452642452351398264644039258576893266561581045801977332979805639991855621337890625 : Int) * 2422464502829487082929132304526702960660593639478650899933111667479444842036978999426595832096533132950675129719891658915649 := rfl
  have hBridge19 : (q11EdgeS004G025082P05LogP4 * (q11EdgeS004G025082P05LogY ^ 2)) = q11EdgeS004G025082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P05LogY ^ 2) 4 q11EdgeS004G025082P05LogP4 q11EdgeS004G025082P05LogP5 q11EdgeS004G025082P05LogP4_exact hBridge19
theorem q11EdgeS004G025082P05LogP6_exact : (q11EdgeS004G025082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P05LogP6 := by
  have hBridge1 : q11EdgeS004G025082P05LogP6 = N3.frac (2474765509399083417457014812349386468563452092094730591018735092558925222845030452235180351515830379591245710849761962890625) (11510890067439476314616933817628775121455958800586864796763868271519797153436739843044957982758102371406893940997285132821496497490250835794523329921) := rfl
  have hBridge2 : q11EdgeS004G025082P05LogP5 = N3.frac (6728915050298492249592452642452351398264644039258576893266561581045801977332979805639991855621337890625) (2422464502829487082929132304526702960660593639478650899933111667479444842036978999426595832096533132950675129719891658915649) := rfl
  have hBridge3 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hInt4 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge8 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge10 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge9.trans hBridge8
  have hInt11 : (2422464502829487082929132304526702960660593639478650899933111667479444842036978999426595832096533132950675129719891658915649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11510890067439476314616933817628775121455958800586864796763868271519797153436739843044957982758102371406893940997285132821496497490250835794523329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6728915050298492249592452642452351398264644039258576893266561581045801977332979805639991855621337890625 : Int) * (367780762708440450625 : Int) * (11510890067439476314616933817628775121455958800586864796763868271519797153436739843044957982758102371406893940997285132821496497490250835794523329921 : Int) = (2474765509399083417457014812349386468563452092094730591018735092558925222845030452235180351515830379591245710849761962890625 : Int) * 2422464502829487082929132304526702960660593639478650899933111667479444842036978999426595832096533132950675129719891658915649 * 4751727034181316609508929 := rfl
  have hBridge15 : (q11EdgeS004G025082P05LogP5 * (q11EdgeS004G025082P05LogY ^ 2)) = N3.frac (2474765509399083417457014812349386468563452092094730591018735092558925222845030452235180351515830379591245710849761962890625) (11510890067439476314616933817628775121455958800586864796763868271519797153436739843044957982758102371406893940997285132821496497490250835794523329921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11510890067439476314616933817628775121455958800586864796763868271519797153436739843044957982758102371406893940997285132821496497490250835794523329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11510890067439476314616933817628775121455958800586864796763868271519797153436739843044957982758102371406893940997285132821496497490250835794523329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2474765509399083417457014812349386468563452092094730591018735092558925222845030452235180351515830379591245710849761962890625 : Int) * 11510890067439476314616933817628775121455958800586864796763868271519797153436739843044957982758102371406893940997285132821496497490250835794523329921 = (2474765509399083417457014812349386468563452092094730591018735092558925222845030452235180351515830379591245710849761962890625 : Int) * 11510890067439476314616933817628775121455958800586864796763868271519797153436739843044957982758102371406893940997285132821496497490250835794523329921 := rfl
  have hBridge19 : (q11EdgeS004G025082P05LogP5 * (q11EdgeS004G025082P05LogY ^ 2)) = q11EdgeS004G025082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P05LogY ^ 2) 5 q11EdgeS004G025082P05LogP5 q11EdgeS004G025082P05LogP6 q11EdgeS004G025082P05LogP5_exact hBridge19
def q11EdgeS004G025082P05LogPositive : QI := ⟨((371388277969 : Rat) / 549755813888), ((185694138985 : Rat) / 274877906944)⟩
theorem q11EdgeS004G025082P05LogPositive_exact : logPos q11EdgeS004G025082P05LogArgument q11EdgeS004G025082P05LogK = q11EdgeS004G025082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082P05LogArgument q11EdgeS004G025082P05LogK q11EdgeS004G025082P05LogDown q11EdgeS004G025082P05LogUp q11EdgeS004G025082P05LogY q11EdgeS004G025082P05LogH0 q11EdgeS004G025082P05LogP6 q11EdgeS004G025082P05LogPositive
    q11EdgeS004G025082P05LogDown_exact q11EdgeS004G025082P05LogUp_exact q11EdgeS004G025082P05LogY_exact q11EdgeS004G025082P05LogH0_exact q11EdgeS004G025082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P05LogDown = N3.frac (1080334016801) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G025082P05LogUp = N3.frac (540167008401) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G025082P05LogY = N3.frac (-19177610975) (2179845644577) := rfl
  have hBridge7 : q11EdgeS004G025082P05LogH0 = N3.frac (20726064374586400106200378846976027066130816742456386630528070791358796448573950766771411520726719768590638176261219481789372) (20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997) := rfl
  have hBridge8 : q11EdgeS004G025082P05LogP6 = N3.frac (2474765509399083417457014812349386468563452092094730591018735092558925222845030452235180351515830379591245710849761962890625) (11510890067439476314616933817628775121455958800586864796763868271519797153436739843044957982758102371406893940997285132821496497490250835794523329921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1080334016801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1080334016800 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2179845644577 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2179845644576 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-19177610975 : Int) * 1 < (0 : Int) * 2179845644577 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19177610974 rfl
  have hBridge16 : q11EdgeS004G025082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G025082P05LogY) = N3.frac (19177610975) (2179845644577) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19177610975) (2179845644577))
  have hInt18 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-19177610975 : Int) * (20726064374586400106200378846976027066130816742456386630528070791358796448573950766771411520726719768590638176261219481789372 : Int) * (45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269 : Int) = (-397476399618624657762409550924925302225327401945845348704458400453939389934962821323945086896130181009873282971321147200847673105557700 : Int) * 2179845644577 * 20725529635318945042838131938728458663429523359984013254983288710657472537427486995094208785714783470800220554270184192944997 := rfl
  have hBridge22 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogH0) = N3.frac (-397476399618624657762409550924925302225327401945845348704458400453939389934962821323945086896130181009873282971321147200847673105557700) (45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-397476399618624657762409550924925302225327401945845348704458400453939389934962821323945086896130181009873282971321147200847673105557700 : Int) * (45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269 : Int) = (-794952799237249315524819101849850604450654803891690697408916800907878779869925642647890173792260362019746565942642294401695346211115400 : Int) * 1 * 45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogH0)) = N3.frac (-794952799237249315524819101849850604450654803891690697408916800907878779869925642647890173792260362019746565942642294401695346211115400) (45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11510890067439476314616933817628775121455958800586864796763868271519797153436739843044957982758102371406893940997285132821496497490250835794523329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25091963578712592246971474544528346670333145974382830098781284535994991077349599933955794244315217316068812977154702816562334091253383695925925692038106675488417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19177610975 : Int) * (2474765509399083417457014812349386468563452092094730591018735092558925222845030452235180351515830379591245710849761962890625 : Int) * (25091963578712592246971474544528346670333145974382830098781284535994991077349599933955794244315217316068812977154702816562334091253383695925925692038106675488417 : Int) = (47460090193603327801564153856049159474038951325242616121989130541675685187837176724994607990334346573887489758314071595668792724609375 : Int) * 2179845644577 * 11510890067439476314616933817628775121455958800586864796763868271519797153436739843044957982758102371406893940997285132821496497490250835794523329921 := rfl
  have hBridge32 : ((-q11EdgeS004G025082P05LogY) * q11EdgeS004G025082P05LogP6) = N3.frac (47460090193603327801564153856049159474038951325242616121989130541675685187837176724994607990334346573887489758314071595668792724609375) (25091963578712592246971474544528346670333145974382830098781284535994991077349599933955794244315217316068812977154702816562334091253383695925925692038106675488417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2179845644577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-19177610975 : Int) * (-19177610975 : Int) * (4751727034181316609508929 : Int) = (367780762708440450625 : Int) * 2179845644577 * 2179845644577 := rfl
  have hBridge37 : (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) = N3.frac (367780762708440450625) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G025082P05LogY ^ 2) = (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogY) := pow_two q11EdgeS004G025082P05LogY
  have hBridge39 : (q11EdgeS004G025082P05LogY ^ 2) = N3.frac (367780762708440450625) (4751727034181316609508929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4751727034181316609508929 - (367780762708440450625 : Int) * 1) * (4751727034181316609508929 : Int) = (4751359253418608169058304 : Int) * 1 * 4751727034181316609508929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G025082P05LogY ^ 2)) = N3.frac (4751359253418608169058304) (4751727034181316609508929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25091963578712592246971474544528346670333145974382830098781284535994991077349599933955794244315217316068812977154702816562334091253383695925925692038106675488417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4751727034181316609508929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25090021476096754320731132022616682965546403519864715101697586608665624258335452634324290079242501499356465821051654340092587736538470990471160993064787789217792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4751359253418608169058304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (47460090193603327801564153856049159474038951325242616121989130541675685187837176724994607990334346573887489758314071595668792724609375 : Int) * 4751727034181316609508929 * (25090021476096754320731132022616682965546403519864715101697586608665624258335452634324290079242501499356465821051654340092587736538470990471160993064787789217792 : Int) = (47460090193603327801564153856049159474038951325242616121989130541675685187837176724994607990334346573887489758314071595668792724609375 : Int) * 25091963578712592246971474544528346670333145974382830098781284535994991077349599933955794244315217316068812977154702816562334091253383695925925692038106675488417 * (4751359253418608169058304 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G025082P05LogY) * q11EdgeS004G025082P05LogP6) / ((1 : Rat) - (q11EdgeS004G025082P05LogY ^ 2))) = N3.frac (47460090193603327801564153856049159474038951325242616121989130541675685187837176724994607990334346573887489758314071595668792724609375) (25090021476096754320731132022616682965546403519864715101697586608665624258335452634324290079242501499356465821051654340092587736538470990471160993064787789217792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25090021476096754320731132022616682965546403519864715101697586608665624258335452634324290079242501499356465821051654340092587736538470990471160993064787789217792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12545010738048377160365566011308341482773201759932357550848793304332812129167726317162145039621250749678232910525827170046293868269235495235580496532393894608896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (47460090193603327801564153856049159474038951325242616121989130541675685187837176724994607990334346573887489758314071595668792724609375 : Int) * (12545010738048377160365566011308341482773201759932357550848793304332812129167726317162145039621250749678232910525827170046293868269235495235580496532393894608896 : Int) = (47460090193603327801564153856049159474038951325242616121989130541675685187837176724994607990334346573887489758314071595668792724609375 : Int) * 1 * 25090021476096754320731132022616682965546403519864715101697586608665624258335452634324290079242501499356465821051654340092587736538470990471160993064787789217792 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G025082P05LogY) * q11EdgeS004G025082P05LogP6) / ((1 : Rat) - (q11EdgeS004G025082P05LogY ^ 2)))) = N3.frac (47460090193603327801564153856049159474038951325242616121989130541675685187837176724994607990334346573887489758314071595668792724609375) (12545010738048377160365566011308341482773201759932357550848793304332812129167726317162145039621250749678232910525827170046293868269235495235580496532393894608896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G025082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G025082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G025082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G025082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((540167008401 : Int) * 1099511627776 - (1080334016801 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G025082P05LogUp - q11EdgeS004G025082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080334016801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1080334016801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1080334016801 : Int) = (1 : Int) * 1099511627776 * (1080334016801 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G025082P05LogUp - q11EdgeS004G025082P05LogDown) / q11EdgeS004G025082P05LogDown) = N3.frac (1) (1080334016801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12545010738048377160365566011308341482773201759932357550848793304332812129167726317162145039621250749678232910525827170046293868269235495235580496532393894608896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-794952799237249315524819101849850604450654803891690697408916800907878779869925642647890173792260362019746565942642294401695346211115400 : Int) * 12545010738048377160365566011308341482773201759932357550848793304332812129167726317162145039621250749678232910525827170046293868269235495235580496532393894608896 - (47460090193603327801564153856049159474038951325242616121989130541675685187837176724994607990334346573887489758314071595668792724609375 : Int) * 45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269) * (965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992 : Int) = (-16996978524091183260134602785279255515698191173299414403825944977945404712953401131879126181992444061516500774655444253052779450298984853444332243779419420189075 : Int) * 45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269 * 12545010738048377160365566011308341482773201759932357550848793304332812129167726317162145039621250749678232910525827170046293868269235495235580496532393894608896 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P05LogY) * q11EdgeS004G025082P05LogP6) / ((1 : Rat) - (q11EdgeS004G025082P05LogY ^ 2))))) = N3.frac (-16996978524091183260134602785279255515698191173299414403825944977945404712953401131879126181992444061516500774655444253052779450298984853444332243779419420189075) (965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G025082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (460608399786818047212671557841654917799728648908038869579008619515240923855740988932364067101877359259235350661510797545225442818036619726724480740067639296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16996978524091183260134602785279255515698191173299414403825944977945404712953401131879126181992444061516500774655444253052779450298984853444332243779419420189075 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992) * (460608399786818047212671557841654917799728648908038869579008619515240923855740988932364067101877359259235350661510797545225442818036619726724480740067639296000000000000000000000 : Int) = (311164622716993857915943438579222797037633394753083007601067724337038098837643531030105303231481619005554420059849712512303090026738324716434376726572281016954755799732712191057 : Int) * 965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P05LogY) * q11EdgeS004G025082P05LogP6) / ((1 : Rat) - (q11EdgeS004G025082P05LogY ^ 2))))) + ((q11EdgeS004G025082P05LogK : Rat) * L2.lo)) = N3.frac (311164622716993857915943438579222797037633394753083007601067724337038098837643531030105303231481619005554420059849712512303090026738324716434376726572281016954755799732712191057) (460608399786818047212671557841654917799728648908038869579008619515240923855740988932364067101877359259235350661510797545225442818036619726724480740067639296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12545010738048377160365566011308341482773201759932357550848793304332812129167726317162145039621250749678232910525827170046293868269235495235580496532393894608896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-794952799237249315524819101849850604450654803891690697408916800907878779869925642647890173792260362019746565942642294401695346211115400 : Int) * 12545010738048377160365566011308341482773201759932357550848793304332812129167726317162145039621250749678232910525827170046293868269235495235580496532393894608896 + (47460090193603327801564153856049159474038951325242616121989130541675685187837176724994607990334346573887489758314071595668792724609375 : Int) * 45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269) * (965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992 : Int) = (-16996978524091183260134595476425365700785709732419720572255385975946900625590518345553022763936925134591285125485813741563407071625562073077306510785339830345325 : Int) * 45178455507101541501885126593452107644957229246056230182224358836846425472810296146218420387336258644584492032116853871882703521372331269 * 12545010738048377160365566011308341482773201759932357550848793304332812129167726317162145039621250749678232910525827170046293868269235495235580496532393894608896 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P05LogY) * q11EdgeS004G025082P05LogP6) / ((1 : Rat) - (q11EdgeS004G025082P05LogY ^ 2))))) = N3.frac (-16996978524091183260134595476425365700785709732419720572255385975946900625590518345553022763936925134591285125485813741563407071625562073077306510785339830345325) (965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1080334016801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16996978524091183260134595476425365700785709732419720572255385975946900625590518345553022763936925134591285125485813741563407071625562073077306510785339830345325 : Int) * 1080334016801 + (1 : Int) * 965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992) * (965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992 : Int) = (-16996978523197046991344256942785148065145763384543232426143244556177394999658017366546561819327262902666805150624302508498226798334643841959879925924310143245933 : Int) * 965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992 * 1080334016801 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P05LogY) * q11EdgeS004G025082P05LogP6) / ((1 : Rat) - (q11EdgeS004G025082P05LogY ^ 2))))) + ((q11EdgeS004G025082P05LogUp - q11EdgeS004G025082P05LogDown) / q11EdgeS004G025082P05LogDown)) = N3.frac (-16996978523197046991344256942785148065145763384543232426143244556177394999658017366546561819327262902666805150624302508498226798334643841959879925924310143245933) (965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G025082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (460608399786818047212671557841654917799728648908038869579008619515240923855740988932364067101877359259235350661510797545225442818036619726724480740067639296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16996978523197046991344256942785148065145763384543232426143244556177394999658017366546561819327262902666805150624302508498226798334643841959879925924310143245933 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992) * (460608399786818047212671557841654917799728648908038869579008619515240923855740988932364067101877359259235350661510797545225442818036619726724480740067639296000000000000000000000 : Int) = (311164622717420215313860381017979659912570727083608846582627590745044195317398332231814187898215883419994184460370980428162205906786518506668950541780639977142802111222291549103 : Int) * 965965826829725041348148582870742294173536535514791531415357084433626533945914926421485168050836307725223934110488692093564627856731133133139698232994329884884992 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P05LogY) * q11EdgeS004G025082P05LogP6) / ((1 : Rat) - (q11EdgeS004G025082P05LogY ^ 2))))) + ((q11EdgeS004G025082P05LogUp - q11EdgeS004G025082P05LogDown) / q11EdgeS004G025082P05LogDown)) + ((q11EdgeS004G025082P05LogK : Rat) * L2.hi)) = N3.frac (311164622717420215313860381017979659912570727083608846582627590745044195317398332231814187898215883419994184460370980428162205906786518506668950541780639977142802111222291549103) (460608399786818047212671557841654917799728648908038869579008619515240923855740988932364067101877359259235350661510797545225442818036619726724480740067639296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (460608399786818047212671557841654917799728648908038869579008619515240923855740988932364067101877359259235350661510797545225442818036619726724480740067639296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (742776555938 : Int) * 460608399786818047212671557841654917799728648908038869579008619515240923855740988932364067101877359259235350661510797545225442818036619726724480740067639296000000000000000000000 ≤ (311164622716993857915943438579222797037633394753083007601067724337038098837643531030105303231481619005554420059849712512303090026738324716434376726572281016954755799732712191057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100701974062172769394337706253025928835979254164972037486301977625217038787890630457633956387850101620304529885865729821529145190214631378644656424277264260691046904401579999232 rfl
  have hInt115 : (311164622716993857915943438579222797037633394753083007601067724337038098837643531030105303231481619005554420059849712512303090026738324716434376726572281016954755799732712191057 : Int) * 1099511627776 < ((742776555938 : Int)+1) * 460608399786818047212671557841654917799728648908038869579008619515240923855740988932364067101877359259235350661510797545225442818036619726724480740067639296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359906425724645277818333851588628988963749394743066832092706641890023885067850358474730110714027257638930820775645067723696297627821988348079824315790375035308953095598420000767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P05LogY) * q11EdgeS004G025082P05LogP6) / ((1 : Rat) - (q11EdgeS004G025082P05LogY ^ 2))))) + ((q11EdgeS004G025082P05LogK : Rat) * L2.lo))) = N3.frac (742776555938) 1099511627776 := root129_rdn_cert (742776555938 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (460608399786818047212671557841654917799728648908038869579008619515240923855740988932364067101877359259235350661510797545225442818036619726724480740067639296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((742776555940 : Int)-1) * 460608399786818047212671557841654917799728648908038869579008619515240923855740988932364067101877359259235350661510797545225442818036619726724480740067639296000000000000000000000 < (311164622717420215313860381017979659912570727083608846582627590745044195317398332231814187898215883419994184460370980428162205906786518506668950541780639977142802111222291549103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108878490873351854668119637924940395763787477899895929767178657096881013574366334327708233640629577480145288298014439036304018001689360085289560602283203967871178131088162684927 rfl
  have hInt119 : (311164622717420215313860381017979659912570727083608846582627590745044195317398332231814187898215883419994184460370980428162205906786518506668950541780639977142802111222291549103 : Int) * 1099511627776 ≤ (742776555940 : Int) * 460608399786818047212671557841654917799728648908038869579008619515240923855740988932364067101877359259235350661510797545225442818036619726724480740067639296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351729908913466192544551919916714522035941171008142939811829962418359910281374654604655833461247781779090062363496358508921424816347259641434920137784435328128821868911837315072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P05LogY) * q11EdgeS004G025082P05LogP6) / ((1 : Rat) - (q11EdgeS004G025082P05LogY ^ 2))))) + ((q11EdgeS004G025082P05LogUp - q11EdgeS004G025082P05LogDown) / q11EdgeS004G025082P05LogDown)) + ((q11EdgeS004G025082P05LogK : Rat) * L2.hi))) = N3.frac (742776555940) 1099511627776 := root129_rup_cert (742776555940 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G025082P05LogPositive.lo = N3.frac (371388277969) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G025082P05LogPositive.hi = N3.frac (185694138985) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (742776555938 : Int) * 549755813888 = (371388277969 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P05LogY) * q11EdgeS004G025082P05LogP6) / ((1 : Rat) - (q11EdgeS004G025082P05LogY ^ 2))))) + ((q11EdgeS004G025082P05LogK : Rat) * L2.lo))) = q11EdgeS004G025082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (742776555940 : Int) * 274877906944 = (185694138985 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G025082P05LogY * q11EdgeS004G025082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P05LogY) * q11EdgeS004G025082P05LogP6) / ((1 : Rat) - (q11EdgeS004G025082P05LogY ^ 2))))) + ((q11EdgeS004G025082P05LogUp - q11EdgeS004G025082P05LogDown) / q11EdgeS004G025082P05LogDown)) + ((q11EdgeS004G025082P05LogK : Rat) * L2.hi))) = q11EdgeS004G025082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G025082P05LogValue : QI := ⟨((371388277969 : Rat) / 549755813888), ((185694138985 : Rat) / 274877906944)⟩
theorem q11EdgeS004G025082P05LogValue_exact : logI q11EdgeS004G025082P05LogArgument = q11EdgeS004G025082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082P05LogArgument q11EdgeS004G025082P05LogK q11EdgeS004G025082P05LogPositive q11EdgeS004G025082P05LogValue q11EdgeS004G025082P05LogK_exact q11EdgeS004G025082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P05LogArgument = N3.frac (17393981146451265428024994998140994420419289) (8851375697891230217968336239428320506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8851375697891230217968336239428320506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8851375697891230217968336239428320506249999 rfl
  have hInt7 : (0 : Int) * 8851375697891230217968336239428320506250000 < (17393981146451265428024994998140994420419289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17393981146451265428024994998140994420419288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P05LogPositive.lo = N3.frac (371388277969) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G025082P05LogPositive.hi = N3.frac (185694138985) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G025082P05LogValue.lo = N3.frac (371388277969) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G025082P05LogValue.hi = N3.frac (185694138985) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (371388277969 : Int) * 549755813888 = (371388277969 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G025082P05LogPositive.lo = q11EdgeS004G025082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (185694138985 : Int) * 274877906944 = (185694138985 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G025082P05LogPositive.hi = q11EdgeS004G025082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082P05AtanMagnitude : Rat := ((3341400655603470828517 : Rat) / 2495801034775000000000)
def q11EdgeS004G025082P05AtanReduced : Rat := ((2495801034775000000000 : Rat) / 3341400655603470828517)
def q11EdgeS004G025082P05AtanRatio : Rat := ((-40997827710412485551 : Rat) / 20853005726738883314068)
def q11EdgeS004G025082P05AtanDown : Rat := ((-2161683015 : Rat) / 1099511627776)
def q11EdgeS004G025082P05AtanUp : Rat := ((-1080841507 : Rat) / 549755813888)
def q11EdgeS004G025082P05AtanIndex : Nat := 3
theorem q11EdgeS004G025082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082P05AtanArgument = q11EdgeS004G025082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082P05AtanArgument = N3.frac (3341400655603470828517) (2495801034775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2495801034775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2495801034774999999999 rfl
  have hInt5 : (0 : Int) * 2495801034775000000000 ≤ (3341400655603470828517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3341400655603470828517 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082P05AtanMagnitude = N3.frac (3341400655603470828517) (2495801034775000000000) := rfl
  have hInt8 : (2495801034775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2495801034775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3341400655603470828517 : Int) * 2495801034775000000000 = (3341400655603470828517 : Int) * 2495801034775000000000 := rfl
  have hBridge11 : q11EdgeS004G025082P05AtanArgument = q11EdgeS004G025082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082P05AtanMagnitude = q11EdgeS004G025082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G025082P05AtanMagnitude = N3.frac (3341400655603470828517) (2495801034775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2495801034775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2495801034774999999999 rfl
  have hInt5 : (1 : Int) * 2495801034775000000000 < (3341400655603470828517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 845599620828470828516 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2495801034775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3341400655603470828517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3341400655603470828517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2495801034775000000000 * (3341400655603470828517 : Int) = (2495801034775000000000 : Int) * 1 * (3341400655603470828517 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082P05AtanMagnitude) = N3.frac (2495801034775000000000) (3341400655603470828517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082P05AtanReduced = N3.frac (2495801034775000000000) (3341400655603470828517) := rfl
  have hInt14 : (3341400655603470828517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3341400655603470828517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2495801034775000000000 : Int) * 3341400655603470828517 = (2495801034775000000000 : Int) * 3341400655603470828517 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082P05AtanMagnitude) = q11EdgeS004G025082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082P05AtanIndex_exact : atIdx q11EdgeS004G025082P05AtanReduced = q11EdgeS004G025082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G025082P05AtanReduced = N3.frac (2495801034775000000000) (3341400655603470828517) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3341400655603470828517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3341400655603470828516 rfl
  have hInt12 : (1 : Int) * 3341400655603470828517 ≤ (2495801034775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16625007622596529171483 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3341400655603470828517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3341400655603470828516 rfl
  have hInt24 : (3 : Int) * 3341400655603470828517 ≤ (2495801034775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9942206311389587514449 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3341400655603470828517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3341400655603470828516 rfl
  have hInt36 : (5 : Int) * 3341400655603470828517 ≤ (2495801034775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3259405000182645857415 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G025082P05AtanIndex]
theorem q11EdgeS004G025082P05AtanRatio_exact : (q11EdgeS004G025082P05AtanReduced - (q11EdgeS004G025082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082P05AtanReduced * ((q11EdgeS004G025082P05AtanIndex : Rat) / 4)) = q11EdgeS004G025082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G025082P05AtanReduced = N3.frac (2495801034775000000000) (3341400655603470828517) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G025082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G025082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G025082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3341400655603470828517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13365602622413883314068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2495801034775000000000 : Int) * 4 - (3 : Int) * 3341400655603470828517) * (13365602622413883314068 : Int) = (-40997827710412485551 : Int) * 3341400655603470828517 * 4 := rfl
  have hBridge16 : (q11EdgeS004G025082P05AtanReduced - ((q11EdgeS004G025082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-40997827710412485551) (13365602622413883314068) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3341400655603470828517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3341400655603470828517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2495801034775000000000 : Int) * (3 : Int) * (3341400655603470828517 : Int) = (1871850776081250000000 : Int) * 3341400655603470828517 * 4 := rfl
  have hBridge22 : (q11EdgeS004G025082P05AtanReduced * ((q11EdgeS004G025082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1871850776081250000000) (3341400655603470828517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3341400655603470828517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3341400655603470828517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3341400655603470828517 + (1871850776081250000000 : Int) * 1) * (3341400655603470828517 : Int) = (5213251431684720828517 : Int) * 1 * 3341400655603470828517 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082P05AtanReduced * ((q11EdgeS004G025082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5213251431684720828517) (3341400655603470828517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13365602622413883314068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3341400655603470828517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20853005726738883314068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5213251431684720828517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-40997827710412485551 : Int) * 3341400655603470828517 * (20853005726738883314068 : Int) = (-40997827710412485551 : Int) * 13365602622413883314068 * (5213251431684720828517 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P05AtanReduced - ((q11EdgeS004G025082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P05AtanReduced * ((q11EdgeS004G025082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-40997827710412485551) (20853005726738883314068) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082P05AtanRatio = N3.frac (-40997827710412485551) (20853005726738883314068) := rfl
  have hInt35 : (20853005726738883314068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20853005726738883314068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-40997827710412485551 : Int) * 20853005726738883314068 = (-40997827710412485551 : Int) * 20853005726738883314068 := rfl
  have hBridge38 : ((q11EdgeS004G025082P05AtanReduced - ((q11EdgeS004G025082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P05AtanReduced * ((q11EdgeS004G025082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082P05AtanDown_exact : rdn q11EdgeS004G025082P05AtanRatio = q11EdgeS004G025082P05AtanDown := by
  have hBridge1 : q11EdgeS004G025082P05AtanRatio = N3.frac (-40997827710412485551) (20853005726738883314068) := rfl
  have hInt2 : 0 < (20853005726738883314068 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-2161683015 : Int) * 20853005726738883314068 ≤ (-40997827710412485551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10033544267513615890444 rfl
  have hInt4 : (-40997827710412485551 : Int) * 1099511627776 < ((-2161683015 : Int)+1) * 20853005726738883314068 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10819461459225267423623 rfl
  have hBridge5 : (rdn q11EdgeS004G025082P05AtanRatio) = N3.frac (-2161683015) 1099511627776 := root129_rdn_cert (-2161683015 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-2161683015 : Int) * 1099511627776 = (-2161683015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082P05AtanRatio) = q11EdgeS004G025082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082P05AtanUp_exact : rup q11EdgeS004G025082P05AtanRatio = q11EdgeS004G025082P05AtanUp := by
  have hBridge1 : q11EdgeS004G025082P05AtanRatio = N3.frac (-40997827710412485551) (20853005726738883314068) := rfl
  have hInt2 : 0 < (20853005726738883314068 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-2161683014 : Int)-1) * 20853005726738883314068 < (-40997827710412485551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10033544267513615890443 rfl
  have hInt4 : (-40997827710412485551 : Int) * 1099511627776 ≤ (-2161683014 : Int) * 20853005726738883314068 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10819461459225267423624 rfl
  have hBridge5 : (rup q11EdgeS004G025082P05AtanRatio) = N3.frac (-2161683014) 1099511627776 := root129_rup_cert (-2161683014 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P05AtanUp = N3.frac (-1080841507) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-2161683014 : Int) * 549755813888 = (-1080841507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082P05AtanRatio) = q11EdgeS004G025082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082P05AtanH0 : Rat := ((198832984429226546978803802213175707770929435481347237359909611445410137938242445349498914474501592587416026914186841683177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G025082P05AtanH1 : Rat := ((164470620328086050719909674935028703091270069059238100869534926503810106308165321880949716160639957 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G025082P05AtanH2 : Rat := ((136046848371393337126110589880338038458159419513352934431718749438341672877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G025082P05AtanH3 : Rat := ((16076469679113023829304953309205567724311803718311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G025082P05AtanH4 : Rat := ((13298141959899804866355911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G025082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P05AtanP1 : Rat := ((4672873457339490225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G025082P05AtanP2 : Rat := ((21835746348307920571742169262870550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G025082P05AtanP3 : Rat := ((102035679532205781343388231320251929327577268002555140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G025082P05AtanP4 : Rat := ((476799818587642688103881104037148980021140048309818630224537635890687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G025082P05AtanP5 : Rat := ((2228025216742479623133033668143040430078228746212546529417551065335246080102379348018056640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G025082P05AtanP6 : Rat := ((10411279897598997817439294382068308909920875669542352602345909362242077744393356690062867220593153743613525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G025082P05AtanH6_exact : hsum (-q11EdgeS004G025082P05AtanDown ^ 2) 6 0 = q11EdgeS004G025082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge8 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (-4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082P05AtanH5_exact : hsum (-q11EdgeS004G025082P05AtanDown ^ 2) 5 1 = q11EdgeS004G025082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge8 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (-4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4672873457339490225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH6)) = q11EdgeS004G025082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P05AtanDown ^ 2) 5 0 q11EdgeS004G025082P05AtanH6 q11EdgeS004G025082P05AtanH5 q11EdgeS004G025082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f7d706242c245fd : q11EdgeS004G025082P05AtanH4 = N3.frac (13298141959899804866355911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanH4_exact : hsum (-q11EdgeS004G025082P05AtanDown ^ 2) 4 2 = q11EdgeS004G025082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge8 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (-4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P05AtanH4 = N3.frac (13298141959899804866355911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f7d706242c245fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4672873457339490225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4672873457339490225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH5) = N3.frac (-4672873457339490225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4672873457339490225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298141959899804866355911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH5)) = N3.frac (13298141959899804866355911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298141959899804866355911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298141959899804866355911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH5)) = q11EdgeS004G025082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P05AtanDown ^ 2) 4 1 q11EdgeS004G025082P05AtanH5 q11EdgeS004G025082P05AtanH4 q11EdgeS004G025082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a9aa344956bedcb3 : q11EdgeS004G025082P05AtanH3 = N3.frac (16076469679113023829304953309205567724311803718311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanH3_exact : hsum (-q11EdgeS004G025082P05AtanDown ^ 2) 3 3 = q11EdgeS004G025082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge8 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (-4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P05AtanH3 = N3.frac (16076469679113023829304953309205567724311803718311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9aa344956bedcb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P05AtanH4 = N3.frac (13298141959899804866355911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f7d706242c245fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4672873457339490225 : Int) * (13298141959899804866355911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6904503844038705082835810506498843350607775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH4) = N3.frac (-6904503844038705082835810506498843350607775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6904503844038705082835810506498843350607775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076469679113023829304953309205567724311803718311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH4)) = N3.frac (16076469679113023829304953309205567724311803718311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076469679113023829304953309205567724311803718311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076469679113023829304953309205567724311803718311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH4)) = q11EdgeS004G025082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P05AtanDown ^ 2) 3 2 q11EdgeS004G025082P05AtanH4 q11EdgeS004G025082P05AtanH3 q11EdgeS004G025082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f376b188e9a3daac : q11EdgeS004G025082P05AtanH2 = N3.frac (136046848371393337126110589880338038458159419513352934431718749438341672877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanH2_exact : hsum (-q11EdgeS004G025082P05AtanDown ^ 2) 2 4 = q11EdgeS004G025082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge8 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (-4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P05AtanH2 = N3.frac (136046848371393337126110589880338038458159419513352934431718749438341672877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f376b188e9a3daac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P05AtanH3 = N3.frac (16076469679113023829304953309205567724311803718311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9aa344956bedcb3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4672873457339490225 : Int) * (16076469679113023829304953309205567724311803718311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-75123308451250360663535373337452111368109213945068728985612238009975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH3) = N3.frac (-75123308451250360663535373337452111368109213945068728985612238009975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-75123308451250360663535373337452111368109213945068728985612238009975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136046848371393337126110589880338038458159419513352934431718749438341672877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH3)) = N3.frac (136046848371393337126110589880338038458159419513352934431718749438341672877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136046848371393337126110589880338038458159419513352934431718749438341672877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136046848371393337126110589880338038458159419513352934431718749438341672877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH3)) = q11EdgeS004G025082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P05AtanDown ^ 2) 2 3 q11EdgeS004G025082P05AtanH3 q11EdgeS004G025082P05AtanH2 q11EdgeS004G025082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_013bc32968e5748b : q11EdgeS004G025082P05AtanH1 = N3.frac (164470620328086050719909674935028703091270069059238100869534926503810106308165321880949716160639957) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanH1_exact : hsum (-q11EdgeS004G025082P05AtanDown ^ 2) 1 5 = q11EdgeS004G025082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge8 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (-4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P05AtanH1 = N3.frac (164470620328086050719909674935028703091270069059238100869534926503810106308165321880949716160639957) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_013bc32968e5748b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P05AtanH2 = N3.frac (136046848371393337126110589880338038458159419513352934431718749438341672877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f376b188e9a3daac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4672873457339490225 : Int) * (136046848371393337126110589880338038458159419513352934431718749438341672877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-127145941341874835665480008936577712726387408054138795759099500270858981333490272788177825465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH2) = N3.frac (-127145941341874835665480008936577712726387408054138795759099500270858981333490272788177825465) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-127145941341874835665480008936577712726387408054138795759099500270858981333490272788177825465 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164470620328086050719909674935028703091270069059238100869534926503810106308165321880949716160639957 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH2)) = N3.frac (164470620328086050719909674935028703091270069059238100869534926503810106308165321880949716160639957) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164470620328086050719909674935028703091270069059238100869534926503810106308165321880949716160639957 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164470620328086050719909674935028703091270069059238100869534926503810106308165321880949716160639957 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH2)) = q11EdgeS004G025082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P05AtanDown ^ 2) 1 4 q11EdgeS004G025082P05AtanH2 q11EdgeS004G025082P05AtanH1 q11EdgeS004G025082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cb7c47fedf73bc13 : q11EdgeS004G025082P05AtanH0 = N3.frac (198832984429226546978803802213175707770929435481347237359909611445410137938242445349498914474501592587416026914186841683177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanH0_exact : hsum (-q11EdgeS004G025082P05AtanDown ^ 2) 0 6 = q11EdgeS004G025082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge8 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (-4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P05AtanH0 = N3.frac (198832984429226546978803802213175707770929435481347237359909611445410137938242445349498914474501592587416026914186841683177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb7c47fedf73bc13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P05AtanH1 = N3.frac (164470620328086050719909674935028703091270069059238100869534926503810106308165321880949716160639957) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_013bc32968e5748b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4672873457339490225 : Int) * (164470620328086050719909674935028703091270069059238100869534926503810106308165321880949716160639957 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-256183465414424701974031056206552457910566502973128051159008219728957054326636983777728069020433148517327714715306775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH1) = N3.frac (-256183465414424701974031056206552457910566502973128051159008219728957054326636983777728069020433148517327714715306775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-256183465414424701974031056206552457910566502973128051159008219728957054326636983777728069020433148517327714715306775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198832984429226546978803802213175707770929435481347237359909611445410137938242445349498914474501592587416026914186841683177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH1)) = N3.frac (198832984429226546978803802213175707770929435481347237359909611445410137938242445349498914474501592587416026914186841683177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198832984429226546978803802213175707770929435481347237359909611445410137938242445349498914474501592587416026914186841683177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198832984429226546978803802213175707770929435481347237359909611445410137938242445349498914474501592587416026914186841683177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P05AtanDown ^ 2)) * q11EdgeS004G025082P05AtanH1)) = q11EdgeS004G025082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P05AtanDown ^ 2) 0 5 q11EdgeS004G025082P05AtanH1 q11EdgeS004G025082P05AtanH0 q11EdgeS004G025082P05AtanH1_exact hBridge33
theorem q11EdgeS004G025082P05AtanP0_exact : (q11EdgeS004G025082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G025082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_52949e7f2e949c30 : q11EdgeS004G025082P05AtanP1 = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanP1_exact : (q11EdgeS004G025082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G025082P05AtanP1 = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52949e7f2e949c30
  have hBridge2 : q11EdgeS004G025082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge10 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4672873457339490225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P05AtanP0 * (q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4672873457339490225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4672873457339490225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P05AtanP0 * (q11EdgeS004G025082P05AtanDown ^ 2)) = q11EdgeS004G025082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P05AtanDown ^ 2) 0 q11EdgeS004G025082P05AtanP0 q11EdgeS004G025082P05AtanP1 q11EdgeS004G025082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_77790046737d3614 : q11EdgeS004G025082P05AtanP2 = N3.frac (21835746348307920571742169262870550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanP2_exact : (q11EdgeS004G025082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G025082P05AtanP2 = N3.frac (21835746348307920571742169262870550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77790046737d3614
  have hBridge2 : q11EdgeS004G025082P05AtanP1 = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52949e7f2e949c30
  have hBridge3 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge10 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4672873457339490225 : Int) * (4672873457339490225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21835746348307920571742169262870550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P05AtanP1 * (q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (21835746348307920571742169262870550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21835746348307920571742169262870550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21835746348307920571742169262870550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P05AtanP1 * (q11EdgeS004G025082P05AtanDown ^ 2)) = q11EdgeS004G025082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P05AtanDown ^ 2) 1 q11EdgeS004G025082P05AtanP1 q11EdgeS004G025082P05AtanP2 q11EdgeS004G025082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b84d1e69a4d6e04e : q11EdgeS004G025082P05AtanP3 = N3.frac (102035679532205781343388231320251929327577268002555140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanP3_exact : (q11EdgeS004G025082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G025082P05AtanP3 = N3.frac (102035679532205781343388231320251929327577268002555140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b84d1e69a4d6e04e
  have hBridge2 : q11EdgeS004G025082P05AtanP2 = N3.frac (21835746348307920571742169262870550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77790046737d3614
  have hBridge3 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge10 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21835746348307920571742169262870550625 : Int) * (4672873457339490225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (102035679532205781343388231320251929327577268002555140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P05AtanP2 * (q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (102035679532205781343388231320251929327577268002555140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102035679532205781343388231320251929327577268002555140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (102035679532205781343388231320251929327577268002555140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P05AtanP2 * (q11EdgeS004G025082P05AtanDown ^ 2)) = q11EdgeS004G025082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P05AtanDown ^ 2) 2 q11EdgeS004G025082P05AtanP2 q11EdgeS004G025082P05AtanP3 q11EdgeS004G025082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac2f6bde7fd30b71 : q11EdgeS004G025082P05AtanP4 = N3.frac (476799818587642688103881104037148980021140048309818630224537635890687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanP4_exact : (q11EdgeS004G025082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G025082P05AtanP4 = N3.frac (476799818587642688103881104037148980021140048309818630224537635890687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac2f6bde7fd30b71
  have hBridge2 : q11EdgeS004G025082P05AtanP3 = N3.frac (102035679532205781343388231320251929327577268002555140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b84d1e69a4d6e04e
  have hBridge3 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge10 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102035679532205781343388231320251929327577268002555140625 : Int) * (4672873457339490225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (476799818587642688103881104037148980021140048309818630224537635890687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P05AtanP3 * (q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (476799818587642688103881104037148980021140048309818630224537635890687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476799818587642688103881104037148980021140048309818630224537635890687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (476799818587642688103881104037148980021140048309818630224537635890687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P05AtanP3 * (q11EdgeS004G025082P05AtanDown ^ 2)) = q11EdgeS004G025082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P05AtanDown ^ 2) 3 q11EdgeS004G025082P05AtanP3 q11EdgeS004G025082P05AtanP4 q11EdgeS004G025082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_01282f59e950cab0 : q11EdgeS004G025082P05AtanP5 = N3.frac (2228025216742479623133033668143040430078228746212546529417551065335246080102379348018056640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanP5_exact : (q11EdgeS004G025082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G025082P05AtanP5 = N3.frac (2228025216742479623133033668143040430078228746212546529417551065335246080102379348018056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01282f59e950cab0
  have hBridge2 : q11EdgeS004G025082P05AtanP4 = N3.frac (476799818587642688103881104037148980021140048309818630224537635890687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac2f6bde7fd30b71
  have hBridge3 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge10 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (476799818587642688103881104037148980021140048309818630224537635890687890625 : Int) * (4672873457339490225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2228025216742479623133033668143040430078228746212546529417551065335246080102379348018056640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P05AtanP4 * (q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (2228025216742479623133033668143040430078228746212546529417551065335246080102379348018056640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2228025216742479623133033668143040430078228746212546529417551065335246080102379348018056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2228025216742479623133033668143040430078228746212546529417551065335246080102379348018056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P05AtanP4 * (q11EdgeS004G025082P05AtanDown ^ 2)) = q11EdgeS004G025082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P05AtanDown ^ 2) 4 q11EdgeS004G025082P05AtanP4 q11EdgeS004G025082P05AtanP5 q11EdgeS004G025082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f1eba90ff22b2d8d : q11EdgeS004G025082P05AtanP6 = N3.frac (10411279897598997817439294382068308909920875669542352602345909362242077744393356690062867220593153743613525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanP6_exact : (q11EdgeS004G025082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G025082P05AtanP6 = N3.frac (10411279897598997817439294382068308909920875669542352602345909362242077744393356690062867220593153743613525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f1eba90ff22b2d8d
  have hBridge2 : q11EdgeS004G025082P05AtanP5 = N3.frac (2228025216742479623133033668143040430078228746212546529417551065335246080102379348018056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01282f59e950cab0
  have hBridge3 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2161683015 : Int) * (-2161683015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4672873457339490225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P05AtanDown ^ 2) = (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanDown) := pow_two q11EdgeS004G025082P05AtanDown
  have hBridge10 : (q11EdgeS004G025082P05AtanDown ^ 2) = N3.frac (4672873457339490225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2228025216742479623133033668143040430078228746212546529417551065335246080102379348018056640625 : Int) * (4672873457339490225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10411279897598997817439294382068308909920875669542352602345909362242077744393356690062867220593153743613525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P05AtanP5 * (q11EdgeS004G025082P05AtanDown ^ 2)) = N3.frac (10411279897598997817439294382068308909920875669542352602345909362242077744393356690062867220593153743613525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10411279897598997817439294382068308909920875669542352602345909362242077744393356690062867220593153743613525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10411279897598997817439294382068308909920875669542352602345909362242077744393356690062867220593153743613525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P05AtanP5 * (q11EdgeS004G025082P05AtanDown ^ 2)) = q11EdgeS004G025082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P05AtanDown ^ 2) 5 q11EdgeS004G025082P05AtanP5 q11EdgeS004G025082P05AtanP6 q11EdgeS004G025082P05AtanP5_exact hBridge19
def q11EdgeS004G025082P05AtanSeries : QI := ⟨((-6754970345794027032061953537140248426719609887998663538936919989806004364465774169321793923823191449909600374838625935829619475767369453774539550980629379515 : Rat) / (1001 * 2 ^ 520)), ((-6754970342669156733195645313527266133790064882137615899117891135290461434116000027188916218723745885163051043554521272967111090951310410754097554852411819589 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G025082P05AtanShifted : QI := ⟨((1051047437226757792510378723277000749506051110463949240939490934655228287948264775906266826256519371973663727124012777496668942293259724180386717778177220736788863183528699401 : Rat) / (477313995361328125 * 2 ^ 520)), ((1051047437228247846785081815591009630338378946670290643443964802654418269069209611141602768557501834102700578258997348318253951481276374958426660305529589921356406833755150839 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G025082P05AtanPositive : QI := ⟨((1522438449267362923211914698616256864876002477099923418543566566975872525840201683592686781186930093840263513518541884393993739125360524531251536580983181650141917580927739401 : Rat) / (477313995361328125 * 2 ^ 520)), ((1522438449268852977494809450926525840738038320522575887926462581695285276596828455476683298313415254042895748059572030368848842240406394386992045292841629030825415871446604279 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G025082P05AtanValue : QI := ⟨((510866777401 : Rat) / 549755813888), ((255433388701 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_42f2f62ed2b25cff : q11EdgeS004G025082P05AtanSeries.lo = N3.frac (-6754970345794027032061953537140248426719609887998663538936919989806004364465774169321793923823191449909600374838625935829619475767369453774539550980629379515) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c45bf6dfd1fd9f1a : q11EdgeS004G025082P05AtanSeries.hi = N3.frac (-6754970342669156733195645313527266133790064882137615899117891135290461434116000027188916218723745885163051043554521272967111090951310410754097554852411819589) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanSeries_exact : atser q11EdgeS004G025082P05AtanRatio = q11EdgeS004G025082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082P05AtanRatio q11EdgeS004G025082P05AtanDown q11EdgeS004G025082P05AtanUp q11EdgeS004G025082P05AtanH0 q11EdgeS004G025082P05AtanP6 q11EdgeS004G025082P05AtanSeries
    q11EdgeS004G025082P05AtanDown_exact q11EdgeS004G025082P05AtanUp_exact q11EdgeS004G025082P05AtanH0_exact q11EdgeS004G025082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P05AtanDown = N3.frac (-2161683015) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G025082P05AtanUp = N3.frac (-1080841507) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G025082P05AtanH0 = N3.frac (198832984429226546978803802213175707770929435481347237359909611445410137938242445349498914474501592587416026914186841683177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb7c47fedf73bc13
  have hBridge7 : q11EdgeS004G025082P05AtanP6 = N3.frac (10411279897598997817439294382068308909920875669542352602345909362242077744393356690062867220593153743613525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f1eba90ff22b2d8d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-2161683015 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2161683014 rfl
  have hBridge11 : q11EdgeS004G025082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-2161683015 : Int) * (198832984429226546978803802213175707770929435481347237359909611445410137938242445349498914474501592587416026914186841683177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-429813885262418496191179744261641336699021671443566672318090048996792694889905813064077542180467743286667128119180558203017732138655 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanH0) = N3.frac (-429813885262418496191179744261641336699021671443566672318090048996792694889905813064077542180467743286667128119180558203017732138655) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G025082P05AtanDown) = N3.frac (2161683015) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2161683015) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2161683015 : Int) * (10411279897598997817439294382068308909920875669542352602345909362242077744393356690062867220593153743613525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22505886919050692862980593459301983940349121928776456443632201423088181778364630635745519352956478672853022561185302734375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G025082P05AtanDown) * q11EdgeS004G025082P05AtanP6) = N3.frac (22505886919050692862980593459301983940349121928776456443632201423088181778364630635745519352956478672853022561185302734375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (22505886919050692862980593459301983940349121928776456443632201423088181778364630635745519352956478672853022561185302734375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22505886919050692862980593459301983940349121928776456443632201423088181778364630635745519352956478672853022561185302734375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G025082P05AtanDown) * q11EdgeS004G025082P05AtanP6) / (13 : Rat)) = N3.frac (22505886919050692862980593459301983940349121928776456443632201423088181778364630635745519352956478672853022561185302734375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-429813885262418496191179744261641336699021671443566672318090048996792694889905813064077542180467743286667128119180558203017732138655 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22505886919050692862980593459301983940349121928776456443632201423088181778364630635745519352956478672853022561185302734375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-6754970345794027032061953537140248426719609887998663538936919989806004364465774169321793923823191449909600374838625935829619475767369453774539550980629379515 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanH0) - (((-q11EdgeS004G025082P05AtanDown) * q11EdgeS004G025082P05AtanP6) / (13 : Rat))) = N3.frac (-6754970345794027032061953537140248426719609887998663538936919989806004364465774169321793923823191449909600374838625935829619475767369453774539550980629379515) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-429813885262418496191179744261641336699021671443566672318090048996792694889905813064077542180467743286667128119180558203017732138655 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22505886919050692862980593459301983940349121928776456443632201423088181778364630635745519352956478672853022561185302734375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-6754970345794027032061953537140244960813024354191962639925527257300477550700997137747501604464172294329606506685508031019639120469653834409065128444008285765 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanH0) + (((-q11EdgeS004G025082P05AtanDown) * q11EdgeS004G025082P05AtanP6) / (13 : Rat))) = N3.frac (-6754970345794027032061953537140244960813024354191962639925527257300477550700997137747501604464172294329606506685508031019639120469653834409065128444008285765) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1080841507 : Int) * 1099511627776 - (-2161683015 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G025082P05AtanUp - q11EdgeS004G025082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-6754970345794027032061953537140244960813024354191962639925527257300477550700997137747501604464172294329606506685508031019639120469653834409065128444008285765 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-6754970342669156733195645313527266133790064882137615899117891135290461434116000027188916218723745885163051043554521272967111090951310410754097554852411819589 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanH0) + (((-q11EdgeS004G025082P05AtanDown) * q11EdgeS004G025082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P05AtanUp - q11EdgeS004G025082P05AtanDown)) = N3.frac (-6754970342669156733195645313527266133790064882137615899117891135290461434116000027188916218723745885163051043554521272967111090951310410754097554852411819589) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G025082P05AtanSeries.lo = N3.frac (-6754970345794027032061953537140248426719609887998663538936919989806004364465774169321793923823191449909600374838625935829619475767369453774539550980629379515) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42f2f62ed2b25cff
  have hBridge53 : q11EdgeS004G025082P05AtanSeries.hi = N3.frac (-6754970342669156733195645313527266133790064882137615899117891135290461434116000027188916218723745885163051043554521272967111090951310410754097554852411819589) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c45bf6dfd1fd9f1a
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-6754970345794027032061953537140248426719609887998663538936919989806004364465774169321793923823191449909600374838625935829619475767369453774539550980629379515 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-6754970345794027032061953537140248426719609887998663538936919989806004364465774169321793923823191449909600374838625935829619475767369453774539550980629379515 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanH0) - (((-q11EdgeS004G025082P05AtanDown) * q11EdgeS004G025082P05AtanP6) / (13 : Rat))) = q11EdgeS004G025082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-6754970342669156733195645313527266133790064882137615899117891135290461434116000027188916218723745885163051043554521272967111090951310410754097554852411819589 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-6754970342669156733195645313527266133790064882137615899117891135290461434116000027188916218723745885163051043554521272967111090951310410754097554852411819589 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G025082P05AtanDown * q11EdgeS004G025082P05AtanH0) + (((-q11EdgeS004G025082P05AtanDown) * q11EdgeS004G025082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P05AtanUp - q11EdgeS004G025082P05AtanDown)) = q11EdgeS004G025082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_feda4dc5356260b8 : q11EdgeS004G025082P05AtanShifted.lo = N3.frac (1051047437226757792510378723277000749506051110463949240939490934655228287948264775906266826256519371973663727124012777496668942293259724180386717778177220736788863183528699401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9dd4b8bcc336c39 : q11EdgeS004G025082P05AtanShifted.hi = N3.frac (1051047437228247846785081815591009630338378946670290643443964802654418269069209611141602768557501834102700578258997348318253951481276374958426660305529589921356406833755150839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanShifted_exact : atanS q11EdgeS004G025082P05AtanReduced = q11EdgeS004G025082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082P05AtanReduced q11EdgeS004G025082P05AtanRatio q11EdgeS004G025082P05AtanIndex q11EdgeS004G025082P05AtanSeries q11EdgeS004G025082P05AtanShifted
    q11EdgeS004G025082P05AtanIndex_exact q11EdgeS004G025082P05AtanRatio_exact q11EdgeS004G025082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082P05AtanSeries.lo = N3.frac (-6754970345794027032061953537140248426719609887998663538936919989806004364465774169321793923823191449909600374838625935829619475767369453774539550980629379515) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42f2f62ed2b25cff
  have hBridge9 : q11EdgeS004G025082P05AtanSeries.hi = N3.frac (-6754970342669156733195645313527266133790064882137615899117891135290461434116000027188916218723745885163051043554521272967111090951310410754097554852411819589) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c45bf6dfd1fd9f1a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-6754970345794027032061953537140248426719609887998663538936919989806004364465774169321793923823191449909600374838625935829619475767369453774539550980629379515 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1051047437226757792510378723277000749506051110463949240939490934655228287948264775906266826256519371973663727124012777496668942293259724180386717778177220736788863183528699401 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G025082P05AtanSeries.lo) = N3.frac (1051047437226757792510378723277000749506051110463949240939490934655228287948264775906266826256519371973663727124012777496668942293259724180386717778177220736788863183528699401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-6754970342669156733195645313527266133790064882137615899117891135290461434116000027188916218723745885163051043554521272967111090951310410754097554852411819589 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1051047437228247846785081815591009630338378946670290643443964802654418269069209611141602768557501834102700578258997348318253951481276374958426660305529589921356406833755150839 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G025082P05AtanSeries.hi) = N3.frac (1051047437228247846785081815591009630338378946670290643443964802654418269069209611141602768557501834102700578258997348318253951481276374958426660305529589921356406833755150839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082P05AtanShifted.lo = N3.frac (1051047437226757792510378723277000749506051110463949240939490934655228287948264775906266826256519371973663727124012777496668942293259724180386717778177220736788863183528699401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_feda4dc5356260b8
  have hBridge21 : q11EdgeS004G025082P05AtanShifted.hi = N3.frac (1051047437228247846785081815591009630338378946670290643443964802654418269069209611141602768557501834102700578258997348318253951481276374958426660305529589921356406833755150839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9dd4b8bcc336c39
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1051047437226757792510378723277000749506051110463949240939490934655228287948264775906266826256519371973663727124012777496668942293259724180386717778177220736788863183528699401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1051047437226757792510378723277000749506051110463949240939490934655228287948264775906266826256519371973663727124012777496668942293259724180386717778177220736788863183528699401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G025082P05AtanSeries.lo) = q11EdgeS004G025082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1051047437228247846785081815591009630338378946670290643443964802654418269069209611141602768557501834102700578258997348318253951481276374958426660305529589921356406833755150839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1051047437228247846785081815591009630338378946670290643443964802654418269069209611141602768557501834102700578258997348318253951481276374958426660305529589921356406833755150839 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G025082P05AtanSeries.hi) = q11EdgeS004G025082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_15bd943477044266 : q11EdgeS004G025082P05AtanPositive.lo = N3.frac (1522438449267362923211914698616256864876002477099923418543566566975872525840201683592686781186930093840263513518541884393993739125360524531251536580983181650141917580927739401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2f04ce3b5245f37 : q11EdgeS004G025082P05AtanPositive.hi = N3.frac (1522438449268852977494809450926525840738038320522575887926462581695285276596828455476683298313415254042895748059572030368848842240406394386992045292841629030825415871446604279) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P05AtanPositive_exact : atanP q11EdgeS004G025082P05AtanMagnitude = q11EdgeS004G025082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082P05AtanMagnitude q11EdgeS004G025082P05AtanReduced q11EdgeS004G025082P05AtanShifted q11EdgeS004G025082P05AtanPositive
    q11EdgeS004G025082P05AtanReduced_exact q11EdgeS004G025082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P05AtanMagnitude = N3.frac (3341400655603470828517) (2495801034775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2495801034775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2495801034774999999999 rfl
  have hInt7 : (1 : Int) * 2495801034775000000000 < (3341400655603470828517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 845599620828470828516 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082P05AtanShifted.lo = N3.frac (1051047437226757792510378723277000749506051110463949240939490934655228287948264775906266826256519371973663727124012777496668942293259724180386717778177220736788863183528699401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_feda4dc5356260b8
  have hBridge24 : q11EdgeS004G025082P05AtanShifted.hi = N3.frac (1051047437228247846785081815591009630338378946670290643443964802654418269069209611141602768557501834102700578258997348318253951481276374958426660305529589921356406833755150839) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9dd4b8bcc336c39
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1051047437228247846785081815591009630338378946670290643443964802654418269069209611141602768557501834102700578258997348318253951481276374958426660305529589921356406833755150839 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1522438449267362923211914698616256864876002477099923418543566566975872525840201683592686781186930093840263513518541884393993739125360524531251536580983181650141917580927739401 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P05AtanShifted.hi) = N3.frac (1522438449267362923211914698616256864876002477099923418543566566975872525840201683592686781186930093840263513518541884393993739125360524531251536580983181650141917580927739401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1051047437226757792510378723277000749506051110463949240939490934655228287948264775906266826256519371973663727124012777496668942293259724180386717778177220736788863183528699401 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1522438449268852977494809450926525840738038320522575887926462581695285276596828455476683298313415254042895748059572030368848842240406394386992045292841629030825415871446604279 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P05AtanShifted.lo) = N3.frac (1522438449268852977494809450926525840738038320522575887926462581695285276596828455476683298313415254042895748059572030368848842240406394386992045292841629030825415871446604279) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082P05AtanPositive.lo = N3.frac (1522438449267362923211914698616256864876002477099923418543566566975872525840201683592686781186930093840263513518541884393993739125360524531251536580983181650141917580927739401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15bd943477044266
  have hBridge46 : q11EdgeS004G025082P05AtanPositive.hi = N3.frac (1522438449268852977494809450926525840738038320522575887926462581695285276596828455476683298313415254042895748059572030368848842240406394386992045292841629030825415871446604279) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2f04ce3b5245f37
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1522438449267362923211914698616256864876002477099923418543566566975872525840201683592686781186930093840263513518541884393993739125360524531251536580983181650141917580927739401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1522438449267362923211914698616256864876002477099923418543566566975872525840201683592686781186930093840263513518541884393993739125360524531251536580983181650141917580927739401 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P05AtanShifted.hi) = q11EdgeS004G025082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1522438449268852977494809450926525840738038320522575887926462581695285276596828455476683298313415254042895748059572030368848842240406394386992045292841629030825415871446604279 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1522438449268852977494809450926525840738038320522575887926462581695285276596828455476683298313415254042895748059572030368848842240406394386992045292841629030825415871446604279 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P05AtanShifted.lo) = q11EdgeS004G025082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082P05AtanValue_exact : atanI q11EdgeS004G025082P05AtanArgument = q11EdgeS004G025082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082P05AtanArgument q11EdgeS004G025082P05AtanMagnitude q11EdgeS004G025082P05AtanPositive q11EdgeS004G025082P05AtanValue
    q11EdgeS004G025082P05AtanMagnitude_exact q11EdgeS004G025082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P05AtanArgument = N3.frac (3341400655603470828517) (2495801034775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2495801034775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2495801034774999999999 rfl
  have hInt7 : (0 : Int) * 2495801034775000000000 ≤ (3341400655603470828517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3341400655603470828517 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P05AtanPositive.lo = N3.frac (1522438449267362923211914698616256864876002477099923418543566566975872525840201683592686781186930093840263513518541884393993739125360524531251536580983181650141917580927739401) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15bd943477044266
  have hBridge10 : q11EdgeS004G025082P05AtanPositive.hi = N3.frac (1522438449268852977494809450926525840738038320522575887926462581695285276596828455476683298313415254042895748059572030368848842240406394386992045292841629030825415871446604279) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2f04ce3b5245f37
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1021733554802 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1522438449267362923211914698616256864876002477099923418543566566975872525840201683592686781186930093840263513518541884393993739125360524531251536580983181650141917580927739401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1094418315303222632226056535263660544501809486329100537107396930520265311785054457145825019968754097553768551867400258584030871541947565907066742010765764815890961025441202176 rfl
  have hInt13 : (1522438449267362923211914698616256864876002477099923418543566566975872525840201683592686781186930093840263513518541884393993739125360524531251536580983181650141917580927739401 : Int) * 1099511627776 < ((1021733554802 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 543913683948796373715544907998552831182619857715453390028990399211849653315485157573251661240360933100250233538443556956082365359268073316124186047716923184109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS004G025082P05AtanPositive.lo) = N3.frac (1021733554802) 1099511627776 := root129_rdn_cert (1021733554802 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1021733554804 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1522438449268852977494809450926525840738038320522575887926462581695285276596828455476683298313415254042895748059572030368848842240406394386992045292841629030825415871446604279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1094418326111413132236633342460930171715059905018545967055779092016627919757755632483108914663941266996017827161385234808330196631828958321666247583639821686401430671016853503 rfl
  have hInt17 : (1522438449268852977494809450926525840738038320522575887926462581695285276596828455476683298313415254042895748059572030368848842240406394386992045292841629030825415871446604279 : Int) * 1099511627776 ≤ (1021733554804 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 543913673140605873704968100801283203969369439026007960080608237715487045342783982235967766545173763658000958244458580731783040269386680901524680474842866313598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS004G025082P05AtanPositive.hi) = N3.frac (1021733554804) 1099511627776 := root129_rup_cert (1021733554804 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082P05AtanValue.lo = N3.frac (510866777401) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G025082P05AtanValue.hi = N3.frac (255433388701) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1021733554802 : Int) * 549755813888 = (510866777401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082P05AtanPositive.lo) = q11EdgeS004G025082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1021733554804 : Int) * 274877906944 = (255433388701 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082P05AtanPositive.hi) = q11EdgeS004G025082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082P05 : EV := ⟨⟨((39356927551 : Rat) / 1099511627776), ((39356927555 : Rat) / 1099511627776)⟩, ⟨((371388277969 : Rat) / 1099511627776), ((185694138985 : Rat) / 549755813888)⟩, ⟨((510866777401 : Rat) / 549755813888), ((255433388701 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G025082P05AtU_exact : edge q11EdgeS004G025082P05U q11EdgeS004G025082Y = q11EdgeS004G025082P05 := by
  refine q11Edge082_exact q11EdgeS004G025082P05U q11EdgeS004G025082Y q11EdgeS004G025082P05LogArgument q11EdgeS004G025082P05AtanArgument q11EdgeS004G025082P05LogValue q11EdgeS004G025082P05AtanValue q11EdgeS004G025082P05
    q11EdgeS004G025082P05LogArgument_exact q11EdgeS004G025082P05AtanArgument_exact q11EdgeS004G025082P05LogValue_exact q11EdgeS004G025082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P05U = N3.frac (3341400655603470828517) (2975126165037582102500) := rfl
  have hBridge5 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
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
  have hInt17 : 0 < (2975126165037582102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2975126165037582102499 rfl
  have hInt18 : (0 : Int) * 2975126165037582102500 ≤ (3341400655603470828517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3341400655603470828517 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082P05LogValue.lo = N3.frac (371388277969) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G025082P05LogValue.hi = N3.frac (185694138985) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (371388277969 : Int) * (1099511627776 : Int) = (371388277969 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.lo) = N3.frac (371388277969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (185694138985 : Int) * (549755813888 : Int) = (185694138985 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.hi) = N3.frac (185694138985) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082P05AtanValue.lo = N3.frac (510866777401) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G025082P05AtanValue.hi = N3.frac (255433388701) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((371388277969 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-728123349807 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.lo) - (1 : Rat)) = N3.frac (-728123349807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3341400655603470828517 : Int) * (-728123349807 : Int) * (3271185812559440317735019479040000 : Int) = (-2432951838405305124755603702046219 : Int) * 2975126165037582102500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2432951838405305124755603702046219) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (510866777401 : Int) * (5111227832124125496460967936 : Int) = (3984443223967454328499296875 : Int) * 1190050466015032841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082P05AtanValue.lo) = N3.frac (3984443223967454328499296875) (5111227832124125496460967936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2432951838405305124755603702046219 : Int) * 5111227832124125496460967936 + (3984443223967454328499296875 : Int) * 3271185812559440317735019479040000) * (3271185812559440317735019479040000 : Int) = (117091824933865645483946297953781 : Int) * 3271185812559440317735019479040000 * 5111227832124125496460967936 := rfl
  have hBridge57 : ((q11EdgeS004G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P05AtanValue.lo)) = N3.frac (117091824933865645483946297953781) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((185694138985 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-364061674903 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.hi) - (1 : Rat)) = N3.frac (-364061674903) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1635592906279720158867509739520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3341400655603470828517 : Int) * (-364061674903 : Int) * (1635592906279720158867509739520000 : Int) = (-1216475919200981862050000115608851 : Int) * 2975126165037582102500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1216475919200981862050000115608851) (1635592906279720158867509739520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2555613916062062748230483968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (255433388701 : Int) * (2555613916062062748230483968 : Int) = (1992221611987626853366484375 : Int) * 1190050466015032841 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082P05AtanValue.hi) = N3.frac (1992221611987626853366484375) (2555613916062062748230483968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1635592906279720158867509739520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2555613916062062748230483968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1635592906279720158867509739520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1216475919200981862050000115608851 : Int) * 2555613916062062748230483968 + (1992221611987626853366484375 : Int) * 1635592906279720158867509739520000) * (1635592906279720158867509739520000 : Int) = (58545912471099324104549884391149 : Int) * 1635592906279720158867509739520000 * 2555613916062062748230483968 := rfl
  have hBridge77 : ((q11EdgeS004G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P05AtanValue.hi)) = N3.frac (58545912471099324104549884391149) (1635592906279720158867509739520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3271185812559440317735019479040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (39356927551 : Int) * 3271185812559440317735019479040000 ≤ (117091824933865645483946297953781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1536080947933155287179802292781056 rfl
  have hInt80 : (117091824933865645483946297953781 : Int) * 1099511627776 < ((39356927551 : Int)+1) * 3271185812559440317735019479040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1735104864626285030555217186258943 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P05AtanValue.lo))) = N3.frac (39356927551) 1099511627776 := root129_rdn_cert (39356927551 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1635592906279720158867509739520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((39356927555 : Int)-1) * 1635592906279720158867509739520000 < (58545912471099324104549884391149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 442378450425085492026800942874623 rfl
  have hInt84 : (58545912471099324104549884391149 : Int) * 1099511627776 ≤ (39356927555 : Int) * 1635592906279720158867509739520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1193214455854634666840708796645376 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P05AtanValue.hi))) = N3.frac (39356927555) 1099511627776 := root129_rup_cert (39356927555 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082P05.g.lo = N3.frac (39356927551) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (39356927551 : Int) * 1099511627776 = (39356927551 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P05AtanValue.lo))) = q11EdgeS004G025082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082P05.g.hi = N3.frac (39356927555) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (39356927555 : Int) * 1099511627776 = (39356927555 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P05AtanValue.hi))) = q11EdgeS004G025082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082P05.l.lo = N3.frac (371388277969) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (371388277969 : Int) * 1099511627776 = (371388277969 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.lo) = q11EdgeS004G025082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082P05.l.hi = N3.frac (185694138985) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (185694138985 : Int) * 549755813888 = (185694138985 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P05LogValue.hi) = q11EdgeS004G025082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082P05.a.lo = N3.frac (510866777401) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (510866777401 : Int) * 549755813888 = (510866777401 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G025082P05AtanValue.lo = q11EdgeS004G025082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082P05.a.hi = N3.frac (255433388701) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (255433388701 : Int) * 274877906944 = (255433388701 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G025082P05AtanValue.hi = q11EdgeS004G025082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082P05_exact : edge (q11EdgeS004G025082X - pinnedEdge 5) q11EdgeS004G025082Y = q11EdgeS004G025082P05 := by
  rw [q11EdgeS004G025082P05U_exact]
  exact q11EdgeS004G025082P05AtU_exact

end Li2Lean.P0.Q11Data
end
