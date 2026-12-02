/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G038.Coordinates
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
def q11EdgeS002G038082E2U : Rat := ((485674471237614375809 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082E2LogArgument : Rat := ((303941561479210550778148135669100684404481 : Rat) / 1588565309224051698690396527212512025000000)
def q11EdgeS002G038082E2AtanArgument : Rat := ((485674471237614375809 : Rat) / 260886698525000000000)
theorem q11EdgeS002G038082E2U_exact : q11EdgeS002G038082X - 2 = q11EdgeS002G038082E2U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 1 - (2 : Int) * 1260383001005667205000) * (1260383001005667205000 : Int) = (485674471237614375809 : Int) * 1260383001005667205000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082X - (2 : Rat)) = N3.frac (485674471237614375809) (1260383001005667205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082E2U = N3.frac (485674471237614375809) (1260383001005667205000) := rfl
  have hInt9 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (485674471237614375809 : Int) * 1260383001005667205000 = (485674471237614375809 : Int) * 1260383001005667205000 := rfl
  have hBridge12 : (q11EdgeS002G038082X - (2 : Rat)) = q11EdgeS002G038082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082E2LogArgument_exact : q11EdgeS002G038082E2U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082E2LogArgument := by
  have hBridge1 : q11EdgeS002G038082E2U = N3.frac (485674471237614375809) (1260383001005667205000) := rfl
  have hInt2 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (485674471237614375809 : Int) * (485674471237614375809 : Int) * (1588565309224051698690396527212512025000000 : Int) = (235879692011936313602523135669100684404481 : Int) * 1260383001005667205000 * 1260383001005667205000 := rfl
  have hBridge6 : (q11EdgeS002G038082E2U * q11EdgeS002G038082E2U) = N3.frac (235879692011936313602523135669100684404481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2U ^ 2) = (q11EdgeS002G038082E2U * q11EdgeS002G038082E2U) := pow_two q11EdgeS002G038082E2U
  have hBridge8 : (q11EdgeS002G038082E2U ^ 2) = N3.frac (235879692011936313602523135669100684404481) (1588565309224051698690396527212512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((235879692011936313602523135669100684404481 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 1588565309224051698690396527212512025000000) * (1588565309224051698690396527212512025000000 : Int) = (303941561479210550778148135669100684404481 : Int) * 1588565309224051698690396527212512025000000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082E2U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (303941561479210550778148135669100684404481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082E2LogArgument = N3.frac (303941561479210550778148135669100684404481) (1588565309224051698690396527212512025000000) := rfl
  have hInt23 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303941561479210550778148135669100684404481 : Int) * 1588565309224051698690396527212512025000000 = (303941561479210550778148135669100684404481 : Int) * 1588565309224051698690396527212512025000000 := rfl
  have hBridge26 : ((q11EdgeS002G038082E2U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082E2AtanArgument_exact : q11EdgeS002G038082E2U / q11EdgeS002G038082Y = q11EdgeS002G038082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G038082E2U = N3.frac (485674471237614375809) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (485674471237614375809 : Int) * 252076600201133441 * (260886698525000000000 : Int) = (485674471237614375809 : Int) * 1260383001005667205000 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082E2U / q11EdgeS002G038082Y) = N3.frac (485674471237614375809) (260886698525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082E2AtanArgument = N3.frac (485674471237614375809) (260886698525000000000) := rfl
  have hInt10 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (485674471237614375809 : Int) * 260886698525000000000 = (485674471237614375809 : Int) * 260886698525000000000 := rfl
  have hBridge13 : (q11EdgeS002G038082E2U / q11EdgeS002G038082Y) = q11EdgeS002G038082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082E2LogK : Int := -2
def q11EdgeS002G038082E2LogDown : Rat := ((841482006613 : Rat) / 1099511627776)
def q11EdgeS002G038082E2LogUp : Rat := ((420741003307 : Rat) / 549755813888)
def q11EdgeS002G038082E2LogY : Rat := ((-258029621163 : Rat) / 1940993634389)
theorem q11EdgeS002G038082E2LogK_exact : logRed q11EdgeS002G038082E2LogArgument = q11EdgeS002G038082E2LogK := by
  have hBridge1 : q11EdgeS002G038082E2LogArgument = N3.frac (303941561479210550778148135669100684404481) (1588565309224051698690396527212512025000000) := rfl
  have hInt2 : (1588565309224051698690396527212512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-788753039452748143770881086026854007366079 : Int) * 303941561479210550778148135669100684404481 + (150912794734163093201073736110876624939339 : Int) * 1588565309224051698690396527212512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082E2LogArgument.num = (303941561479210550778148135669100684404481 : Int) ∧ q11EdgeS002G038082E2LogArgument.den = (1588565309224051698690396527212512025000000 : Nat) := N3.canonical hInt2 (-788753039452748143770881086026854007366079) (150912794734163093201073736110876624939339) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 303941561479210550778148135669100684404481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (303941561479210550778148135669100684404481 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 303941561479210550778148135669100684404481 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1588565309224051698690396527212512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1588565309224051698690396527212512025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1588565309224051698690396527212512025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198570663653006462336299565901564003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (303941561479210550778148135669100684404481 : Int) * 8 * (198570663653006462336299565901564003125000 : Int) = (303941561479210550778148135669100684404481 : Int) * 1588565309224051698690396527212512025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G038082E2LogArgument / pow2z (-3 : Int)) = N3.frac (303941561479210550778148135669100684404481) (198570663653006462336299565901564003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (198570663653006462336299565901564003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198570663653006462336299565901564003124999 rfl
  have hInt42 : (4 : Int) * 198570663653006462336299565901564003125000 < (303941561479210550778148135669100684404481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117542029825605802989246143401046040713442 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G038082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G038082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 303941561479210550778148135669100684404481 : Int) - (Nat.log2 1588565309224051698690396527212512025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G038082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G038082E2LogDown_exact : rdn (q11EdgeS002G038082E2LogArgument / pow2z q11EdgeS002G038082E2LogK) = q11EdgeS002G038082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G038082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G038082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G038082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G038082E2LogArgument = N3.frac (303941561479210550778148135669100684404481) (1588565309224051698690396527212512025000000) := rfl
  have hInt11 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (303941561479210550778148135669100684404481 : Int) * 4 * (397141327306012924672599131803128006250000 : Int) = (303941561479210550778148135669100684404481 : Int) * 1588565309224051698690396527212512025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082E2LogArgument / pow2z q11EdgeS002G038082E2LogK) = N3.frac (303941561479210550778148135669100684404481) (397141327306012924672599131803128006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (397141327306012924672599131803128006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (841482006613 : Int) * 397141327306012924672599131803128006250000 ≤ (303941561479210550778148135669100684404481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372005715503626612534760846258556167214256 rfl
  have hInt19 : (303941561479210550778148135669100684404481 : Int) * 1099511627776 < ((841482006613 : Int)+1) * 397141327306012924672599131803128006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25135611802386312137838285544571839035743 rfl
  have hBridge20 : (rdn (q11EdgeS002G038082E2LogArgument / pow2z q11EdgeS002G038082E2LogK)) = N3.frac (841482006613) 1099511627776 := root129_rdn_cert (841482006613 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G038082E2LogDown = N3.frac (841482006613) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (841482006613 : Int) * 1099511627776 = (841482006613 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G038082E2LogArgument / pow2z q11EdgeS002G038082E2LogK)) = q11EdgeS002G038082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G038082E2LogUp_exact : rup (q11EdgeS002G038082E2LogArgument / pow2z q11EdgeS002G038082E2LogK) = q11EdgeS002G038082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G038082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G038082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G038082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G038082E2LogArgument = N3.frac (303941561479210550778148135669100684404481) (1588565309224051698690396527212512025000000) := rfl
  have hInt18 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (303941561479210550778148135669100684404481 : Int) * 4 * (397141327306012924672599131803128006250000 : Int) = (303941561479210550778148135669100684404481 : Int) * 1588565309224051698690396527212512025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G038082E2LogArgument / pow2z q11EdgeS002G038082E2LogK) = N3.frac (303941561479210550778148135669100684404481) (397141327306012924672599131803128006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (397141327306012924672599131803128006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((841482006614 : Int)-1) * 397141327306012924672599131803128006250000 < (303941561479210550778148135669100684404481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372005715503626612534760846258556167214255 rfl
  have hInt26 : (303941561479210550778148135669100684404481 : Int) * 1099511627776 ≤ (841482006614 : Int) * 397141327306012924672599131803128006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25135611802386312137838285544571839035744 rfl
  have hBridge27 : (rup (q11EdgeS002G038082E2LogArgument / pow2z q11EdgeS002G038082E2LogK)) = N3.frac (841482006614) 1099511627776 := root129_rup_cert (841482006614 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G038082E2LogUp = N3.frac (420741003307) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (841482006614 : Int) * 549755813888 = (420741003307 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G038082E2LogArgument / pow2z q11EdgeS002G038082E2LogK)) = q11EdgeS002G038082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G038082E2LogY_exact : logCoordinate q11EdgeS002G038082E2LogDown = q11EdgeS002G038082E2LogY := by
  have hBridge1 : q11EdgeS002G038082E2LogDown = N3.frac (841482006613) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((841482006613 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-258029621163 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082E2LogDown - (1 : Rat)) = N3.frac (-258029621163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((841482006613 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1940993634389 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082E2LogDown + (1 : Rat)) = N3.frac (1940993634389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-258029621163 : Int) * 1099511627776 * (1940993634389 : Int) = (-258029621163 : Int) * 1099511627776 * (1940993634389 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082E2LogDown - (1 : Rat)) / (q11EdgeS002G038082E2LogDown + (1 : Rat))) = N3.frac (-258029621163) (1940993634389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082E2LogDown = ((q11EdgeS002G038082E2LogDown - (1 : Rat)) / (q11EdgeS002G038082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082E2LogDown = N3.frac (-258029621163) (1940993634389) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt23 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-258029621163 : Int) * 1940993634389 = (-258029621163 : Int) * 1940993634389 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082E2LogDown = q11EdgeS002G038082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082E2LogH0 : Rat := ((293954397485064260983293283137185858883240412864598871973763487043888515243920847038124500980573213402451811828018838330201132 : Rat) / 292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385)
def q11EdgeS002G038082E2LogH1 : Rat := ((78395775162171070188045227816843821232869882341213973556086365003221263121092287391945737324591967489 : Rat) / 232688474817107832736555959545915171624311008025858555327857084981148509712501384083279829874901531555)
def q11EdgeS002G038082E2LogH2 : Rat := ((4170217098615961441932211451594440438913958440125822171101238570694273682272 : Rat) / 20587584564917336355223510487496824196785554391917549919291026360690573386985)
def q11EdgeS002G038082E2LogH3 : Rat := ((158308054277963649513026212937860739456598946240775 : Rat) / 1092916970341824979286460774114512656161505724836157)
def q11EdgeS002G038082E2LogH4 : Rat := ((42041232744702500714689652 : Rat) / 372978172585123281336928779)
def q11EdgeS002G038082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082E2LogP1 : Rat := ((66579285397521297472569 : Rat) / 3767456288738619003403321)
def q11EdgeS002G038082E2LogP2 : Rat := ((4432801244044592674015084210604692827307459761 : Rat) / 14193726887556168562161828235253411118980593829041)
def q11EdgeS002G038082E2LogP3 : Rat := ((295132739137732390322786842664933454417192123372758391675888968796009 : Rat) / 53474245623161912610970157110381361550092349069915714076080587949845645161)
def q11EdgeS002G038082E2LogP4 : Rat := ((19649726869203288457696692033642296280825081951727571797331634158600036973230200198634177121 : Rat) / 201461882958534920118230268005121360713689184437972775175633839810518190227273925613229289934979681)
def q11EdgeS002G038082E2LogP5 : Rat := ((1308264773208028385189490863686347505123814475670595363767768994543006289200634294173805824212676680336000384893849 : Rat) / 758998837893256003281593887762950831819274773854874303994116416277798918620641770635256361696308239030110005251343982920601)
def q11EdgeS002G038082E2LogP6 : Rat := ((87103333710940796228932561321756246015536973653724564948778862422170178452974061196958834428821083743542947737138942263170427691054328081 : Rat) / 2859494944966250967585985066980456874902257598502138698120176853682194035175188960810885031868522411620111771964711183238118296691928645316322715921)
theorem q11EdgeS002G038082E2LogH6_exact : hsum (q11EdgeS002G038082E2LogY ^ 2) 6 0 = q11EdgeS002G038082E2LogH6 := by
  have hBridge1 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt2 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge6 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge8 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082E2LogH5_exact : hsum (q11EdgeS002G038082E2LogY ^ 2) 5 1 = q11EdgeS002G038082E2LogH5 := by
  have hBridge1 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt2 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge6 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge8 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (66579285397521297472569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3767456288738619003403321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH6)) = q11EdgeS002G038082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082E2LogY ^ 2) 5 0 q11EdgeS002G038082E2LogH6 q11EdgeS002G038082E2LogH5 q11EdgeS002G038082E2LogH6_exact hBridge32
theorem q11EdgeS002G038082E2LogH4_exact : hsum (q11EdgeS002G038082E2LogY ^ 2) 4 2 = q11EdgeS002G038082E2LogH4 := by
  have hBridge1 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt2 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge6 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge8 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E2LogH4 = N3.frac (42041232744702500714689652) (372978172585123281336928779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41442019176124809037436531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (66579285397521297472569 : Int) * (1 : Int) * (41442019176124809037436531 : Int) = (66579285397521297472569 : Int) * 3767456288738619003403321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH5) = N3.frac (66579285397521297472569) (41442019176124809037436531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41442019176124809037436531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (372978172585123281336928779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41442019176124809037436531 + (66579285397521297472569 : Int) * 9) * (372978172585123281336928779 : Int) = (42041232744702500714689652 : Int) * 9 * 41442019176124809037436531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH5)) = N3.frac (42041232744702500714689652) (372978172585123281336928779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (372978172585123281336928779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372978172585123281336928779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42041232744702500714689652 : Int) * 372978172585123281336928779 = (42041232744702500714689652 : Int) * 372978172585123281336928779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH5)) = q11EdgeS002G038082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082E2LogY ^ 2) 4 1 q11EdgeS002G038082E2LogH5 q11EdgeS002G038082E2LogH4 q11EdgeS002G038082E2LogH5_exact hBridge32
theorem q11EdgeS002G038082E2LogH3_exact : hsum (q11EdgeS002G038082E2LogY ^ 2) 3 3 = q11EdgeS002G038082E2LogH3 := by
  have hBridge1 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt2 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge6 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge8 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E2LogH3 = N3.frac (158308054277963649513026212937860739456598946240775) (1092916970341824979286460774114512656161505724836157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082E2LogH4 = N3.frac (42041232744702500714689652) (372978172585123281336928779) := rfl
  have hInt19 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (372978172585123281336928779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156130995763117854183780110587787522308786532119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (66579285397521297472569 : Int) * (42041232744702500714689652 : Int) * (156130995763117854183780110587787522308786532119451 : Int) = (311008359263685047035157478581888163973202017332 : Int) * 3767456288738619003403321 * 372978172585123281336928779 := rfl
  have hBridge23 : ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH4) = N3.frac (311008359263685047035157478581888163973202017332) (156130995763117854183780110587787522308786532119451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156130995763117854183780110587787522308786532119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1092916970341824979286460774114512656161505724836157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 156130995763117854183780110587787522308786532119451 + (311008359263685047035157478581888163973202017332 : Int) * 7) * (1092916970341824979286460774114512656161505724836157 : Int) = (158308054277963649513026212937860739456598946240775 : Int) * 7 * 156130995763117854183780110587787522308786532119451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH4)) = N3.frac (158308054277963649513026212937860739456598946240775) (1092916970341824979286460774114512656161505724836157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1092916970341824979286460774114512656161505724836157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1092916970341824979286460774114512656161505724836157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158308054277963649513026212937860739456598946240775 : Int) * 1092916970341824979286460774114512656161505724836157 = (158308054277963649513026212937860739456598946240775 : Int) * 1092916970341824979286460774114512656161505724836157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH4)) = q11EdgeS002G038082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082E2LogY ^ 2) 3 2 q11EdgeS002G038082E2LogH4 q11EdgeS002G038082E2LogH3 q11EdgeS002G038082E2LogH4_exact hBridge32
theorem q11EdgeS002G038082E2LogH2_exact : hsum (q11EdgeS002G038082E2LogY ^ 2) 2 4 = q11EdgeS002G038082E2LogH2 := by
  have hBridge1 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt2 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge6 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge8 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E2LogH2 = N3.frac (4170217098615961441932211451594440438913958440125822171101238570694273682272) (20587584564917336355223510487496824196785554391917549919291026360690573386985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082E2LogH3 = N3.frac (158308054277963649513026212937860739456598946240775) (1092916970341824979286460774114512656161505724836157) := rfl
  have hInt19 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1092916970341824979286460774114512656161505724836157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4117516912983467271044702097499364839357110878383509983858205272138114677397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (66579285397521297472569 : Int) * (158308054277963649513026212937860739456598946240775 : Int) * (4117516912983467271044702097499364839357110878383509983858205272138114677397 : Int) = (10540037126498834177501870819015119911369512348462437448606659711231800975 : Int) * 3767456288738619003403321 * 1092916970341824979286460774114512656161505724836157 := rfl
  have hBridge23 : ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH3) = N3.frac (10540037126498834177501870819015119911369512348462437448606659711231800975) (4117516912983467271044702097499364839357110878383509983858205272138114677397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4117516912983467271044702097499364839357110878383509983858205272138114677397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20587584564917336355223510487496824196785554391917549919291026360690573386985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4117516912983467271044702097499364839357110878383509983858205272138114677397 + (10540037126498834177501870819015119911369512348462437448606659711231800975 : Int) * 5) * (20587584564917336355223510487496824196785554391917549919291026360690573386985 : Int) = (4170217098615961441932211451594440438913958440125822171101238570694273682272 : Int) * 5 * 4117516912983467271044702097499364839357110878383509983858205272138114677397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH3)) = N3.frac (4170217098615961441932211451594440438913958440125822171101238570694273682272) (20587584564917336355223510487496824196785554391917549919291026360690573386985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20587584564917336355223510487496824196785554391917549919291026360690573386985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20587584564917336355223510487496824196785554391917549919291026360690573386985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4170217098615961441932211451594440438913958440125822171101238570694273682272 : Int) * 20587584564917336355223510487496824196785554391917549919291026360690573386985 = (4170217098615961441932211451594440438913958440125822171101238570694273682272 : Int) * 20587584564917336355223510487496824196785554391917549919291026360690573386985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH3)) = q11EdgeS002G038082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082E2LogY ^ 2) 2 3 q11EdgeS002G038082E2LogH3 q11EdgeS002G038082E2LogH2 q11EdgeS002G038082E2LogH3_exact hBridge32
theorem q11EdgeS002G038082E2LogH1_exact : hsum (q11EdgeS002G038082E2LogY ^ 2) 1 5 = q11EdgeS002G038082E2LogH1 := by
  have hBridge1 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt2 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge6 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge8 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E2LogH1 = N3.frac (78395775162171070188045227816843821232869882341213973556086365003221263121092287391945737324591967489) (232688474817107832736555959545915171624311008025858555327857084981148509712501384083279829874901531555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082E2LogH2 = N3.frac (4170217098615961441932211451594440438913958440125822171101238570694273682272) (20587584564917336355223510487496824196785554391917549919291026360690573386985) := rfl
  have hInt19 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20587584564917336355223510487496824196785554391917549919291026360690573386985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77562824939035944245518653181971723874770336008619518442619028327049503237500461361093276624967177185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (66579285397521297472569 : Int) * (4170217098615961441932211451594440438913958440125822171101238570694273682272 : Int) * (77562824939035944245518653181971723874770336008619518442619028327049503237500461361093276624967177185 : Int) = (277650074378375314175524878290699119366515444198151704489112225390586627863942010284153566541596768 : Int) * 3767456288738619003403321 * 20587584564917336355223510487496824196785554391917549919291026360690573386985 := rfl
  have hBridge23 : ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH2) = N3.frac (277650074378375314175524878290699119366515444198151704489112225390586627863942010284153566541596768) (77562824939035944245518653181971723874770336008619518442619028327049503237500461361093276624967177185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77562824939035944245518653181971723874770336008619518442619028327049503237500461361093276624967177185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232688474817107832736555959545915171624311008025858555327857084981148509712501384083279829874901531555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77562824939035944245518653181971723874770336008619518442619028327049503237500461361093276624967177185 + (277650074378375314175524878290699119366515444198151704489112225390586627863942010284153566541596768 : Int) * 3) * (232688474817107832736555959545915171624311008025858555327857084981148509712501384083279829874901531555 : Int) = (78395775162171070188045227816843821232869882341213973556086365003221263121092287391945737324591967489 : Int) * 3 * 77562824939035944245518653181971723874770336008619518442619028327049503237500461361093276624967177185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH2)) = N3.frac (78395775162171070188045227816843821232869882341213973556086365003221263121092287391945737324591967489) (232688474817107832736555959545915171624311008025858555327857084981148509712501384083279829874901531555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232688474817107832736555959545915171624311008025858555327857084981148509712501384083279829874901531555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232688474817107832736555959545915171624311008025858555327857084981148509712501384083279829874901531555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78395775162171070188045227816843821232869882341213973556086365003221263121092287391945737324591967489 : Int) * 232688474817107832736555959545915171624311008025858555327857084981148509712501384083279829874901531555 = (78395775162171070188045227816843821232869882341213973556086365003221263121092287391945737324591967489 : Int) * 232688474817107832736555959545915171624311008025858555327857084981148509712501384083279829874901531555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH2)) = q11EdgeS002G038082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082E2LogY ^ 2) 1 4 q11EdgeS002G038082E2LogH2 q11EdgeS002G038082E2LogH1 q11EdgeS002G038082E2LogH2_exact hBridge32
theorem q11EdgeS002G038082E2LogH0_exact : hsum (q11EdgeS002G038082E2LogY ^ 2) 0 6 = q11EdgeS002G038082E2LogH0 := by
  have hBridge1 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt2 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge6 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge8 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082E2LogH0 = N3.frac (293954397485064260983293283137185858883240412864598871973763487043888515243920847038124500980573213402451811828018838330201132) (292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082E2LogH1 = N3.frac (78395775162171070188045227816843821232869882341213973556086365003221263121092287391945737324591967489) (232688474817107832736555959545915171624311008025858555327857084981148509712501384083279829874901531555) := rfl
  have hInt19 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232688474817107832736555959545915171624311008025858555327857084981148509712501384083279829874901531555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (66579285397521297472569 : Int) * (78395775162171070188045227816843821232869882341213973556086365003221263121092287391945737324591967489 : Int) * (292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 : Int) = (1739844896160699719879636348449788632819624930472264936028666776935931574973765343550801727494541375859459806251404905769747 : Int) * 3767456288738619003403321 * 232688474817107832736555959545915171624311008025858555327857084981148509712501384083279829874901531555 := rfl
  have hBridge23 : ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH1) = N3.frac (1739844896160699719879636348449788632819624930472264936028666776935931574973765343550801727494541375859459806251404905769747) (292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 + (1739844896160699719879636348449788632819624930472264936028666776935931574973765343550801727494541375859459806251404905769747 : Int) * 1) * (292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 : Int) = (293954397485064260983293283137185858883240412864598871973763487043888515243920847038124500980573213402451811828018838330201132 : Int) * 1 * 292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH1)) = N3.frac (293954397485064260983293283137185858883240412864598871973763487043888515243920847038124500980573213402451811828018838330201132) (292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (293954397485064260983293283137185858883240412864598871973763487043888515243920847038124500980573213402451811828018838330201132 : Int) * 292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 = (293954397485064260983293283137185858883240412864598871973763487043888515243920847038124500980573213402451811828018838330201132 : Int) * 292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082E2LogY ^ 2) * q11EdgeS002G038082E2LogH1)) = q11EdgeS002G038082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082E2LogY ^ 2) 0 5 q11EdgeS002G038082E2LogH1 q11EdgeS002G038082E2LogH0 q11EdgeS002G038082E2LogH1_exact hBridge32
theorem q11EdgeS002G038082E2LogP0_exact : (q11EdgeS002G038082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082E2LogP0 := by
  have hBridge1 : q11EdgeS002G038082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082E2LogP1_exact : (q11EdgeS002G038082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082E2LogP1 := by
  have hBridge1 : q11EdgeS002G038082E2LogP1 = N3.frac (66579285397521297472569) (3767456288738619003403321) := rfl
  have hBridge2 : q11EdgeS002G038082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt4 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge8 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge10 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (66579285397521297472569 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1 * 3767456288738619003403321 := rfl
  have hBridge15 : (q11EdgeS002G038082E2LogP0 * (q11EdgeS002G038082E2LogY ^ 2)) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66579285397521297472569 : Int) * 3767456288738619003403321 = (66579285397521297472569 : Int) * 3767456288738619003403321 := rfl
  have hBridge19 : (q11EdgeS002G038082E2LogP0 * (q11EdgeS002G038082E2LogY ^ 2)) = q11EdgeS002G038082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E2LogY ^ 2) 0 q11EdgeS002G038082E2LogP0 q11EdgeS002G038082E2LogP1 q11EdgeS002G038082E2LogP0_exact hBridge19
theorem q11EdgeS002G038082E2LogP2_exact : (q11EdgeS002G038082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082E2LogP2 := by
  have hBridge1 : q11EdgeS002G038082E2LogP2 = N3.frac (4432801244044592674015084210604692827307459761) (14193726887556168562161828235253411118980593829041) := rfl
  have hBridge2 : q11EdgeS002G038082E2LogP1 = N3.frac (66579285397521297472569) (3767456288738619003403321) := rfl
  have hBridge3 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt4 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge8 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge10 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge9.trans hBridge8
  have hInt11 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14193726887556168562161828235253411118980593829041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66579285397521297472569 : Int) * (66579285397521297472569 : Int) * (14193726887556168562161828235253411118980593829041 : Int) = (4432801244044592674015084210604692827307459761 : Int) * 3767456288738619003403321 * 3767456288738619003403321 := rfl
  have hBridge15 : (q11EdgeS002G038082E2LogP1 * (q11EdgeS002G038082E2LogY ^ 2)) = N3.frac (4432801244044592674015084210604692827307459761) (14193726887556168562161828235253411118980593829041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14193726887556168562161828235253411118980593829041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14193726887556168562161828235253411118980593829041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4432801244044592674015084210604692827307459761 : Int) * 14193726887556168562161828235253411118980593829041 = (4432801244044592674015084210604692827307459761 : Int) * 14193726887556168562161828235253411118980593829041 := rfl
  have hBridge19 : (q11EdgeS002G038082E2LogP1 * (q11EdgeS002G038082E2LogY ^ 2)) = q11EdgeS002G038082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E2LogY ^ 2) 1 q11EdgeS002G038082E2LogP1 q11EdgeS002G038082E2LogP2 q11EdgeS002G038082E2LogP1_exact hBridge19
theorem q11EdgeS002G038082E2LogP3_exact : (q11EdgeS002G038082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082E2LogP3 := by
  have hBridge1 : q11EdgeS002G038082E2LogP3 = N3.frac (295132739137732390322786842664933454417192123372758391675888968796009) (53474245623161912610970157110381361550092349069915714076080587949845645161) := rfl
  have hBridge2 : q11EdgeS002G038082E2LogP2 = N3.frac (4432801244044592674015084210604692827307459761) (14193726887556168562161828235253411118980593829041) := rfl
  have hBridge3 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt4 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge8 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge10 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge9.trans hBridge8
  have hInt11 : (14193726887556168562161828235253411118980593829041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53474245623161912610970157110381361550092349069915714076080587949845645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4432801244044592674015084210604692827307459761 : Int) * (66579285397521297472569 : Int) * (53474245623161912610970157110381361550092349069915714076080587949845645161 : Int) = (295132739137732390322786842664933454417192123372758391675888968796009 : Int) * 14193726887556168562161828235253411118980593829041 * 3767456288738619003403321 := rfl
  have hBridge15 : (q11EdgeS002G038082E2LogP2 * (q11EdgeS002G038082E2LogY ^ 2)) = N3.frac (295132739137732390322786842664933454417192123372758391675888968796009) (53474245623161912610970157110381361550092349069915714076080587949845645161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53474245623161912610970157110381361550092349069915714076080587949845645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53474245623161912610970157110381361550092349069915714076080587949845645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (295132739137732390322786842664933454417192123372758391675888968796009 : Int) * 53474245623161912610970157110381361550092349069915714076080587949845645161 = (295132739137732390322786842664933454417192123372758391675888968796009 : Int) * 53474245623161912610970157110381361550092349069915714076080587949845645161 := rfl
  have hBridge19 : (q11EdgeS002G038082E2LogP2 * (q11EdgeS002G038082E2LogY ^ 2)) = q11EdgeS002G038082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E2LogY ^ 2) 2 q11EdgeS002G038082E2LogP2 q11EdgeS002G038082E2LogP3 q11EdgeS002G038082E2LogP2_exact hBridge19
theorem q11EdgeS002G038082E2LogP4_exact : (q11EdgeS002G038082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082E2LogP4 := by
  have hBridge1 : q11EdgeS002G038082E2LogP4 = N3.frac (19649726869203288457696692033642296280825081951727571797331634158600036973230200198634177121) (201461882958534920118230268005121360713689184437972775175633839810518190227273925613229289934979681) := rfl
  have hBridge2 : q11EdgeS002G038082E2LogP3 = N3.frac (295132739137732390322786842664933454417192123372758391675888968796009) (53474245623161912610970157110381361550092349069915714076080587949845645161) := rfl
  have hBridge3 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt4 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge8 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge10 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge9.trans hBridge8
  have hInt11 : (53474245623161912610970157110381361550092349069915714076080587949845645161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (201461882958534920118230268005121360713689184437972775175633839810518190227273925613229289934979681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (295132739137732390322786842664933454417192123372758391675888968796009 : Int) * (66579285397521297472569 : Int) * (201461882958534920118230268005121360713689184437972775175633839810518190227273925613229289934979681 : Int) = (19649726869203288457696692033642296280825081951727571797331634158600036973230200198634177121 : Int) * 53474245623161912610970157110381361550092349069915714076080587949845645161 * 3767456288738619003403321 := rfl
  have hBridge15 : (q11EdgeS002G038082E2LogP3 * (q11EdgeS002G038082E2LogY ^ 2)) = N3.frac (19649726869203288457696692033642296280825081951727571797331634158600036973230200198634177121) (201461882958534920118230268005121360713689184437972775175633839810518190227273925613229289934979681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (201461882958534920118230268005121360713689184437972775175633839810518190227273925613229289934979681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (201461882958534920118230268005121360713689184437972775175633839810518190227273925613229289934979681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19649726869203288457696692033642296280825081951727571797331634158600036973230200198634177121 : Int) * 201461882958534920118230268005121360713689184437972775175633839810518190227273925613229289934979681 = (19649726869203288457696692033642296280825081951727571797331634158600036973230200198634177121 : Int) * 201461882958534920118230268005121360713689184437972775175633839810518190227273925613229289934979681 := rfl
  have hBridge19 : (q11EdgeS002G038082E2LogP3 * (q11EdgeS002G038082E2LogY ^ 2)) = q11EdgeS002G038082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E2LogY ^ 2) 3 q11EdgeS002G038082E2LogP3 q11EdgeS002G038082E2LogP4 q11EdgeS002G038082E2LogP3_exact hBridge19
theorem q11EdgeS002G038082E2LogP5_exact : (q11EdgeS002G038082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082E2LogP5 := by
  have hBridge1 : q11EdgeS002G038082E2LogP5 = N3.frac (1308264773208028385189490863686347505123814475670595363767768994543006289200634294173805824212676680336000384893849) (758998837893256003281593887762950831819274773854874303994116416277798918620641770635256361696308239030110005251343982920601) := rfl
  have hBridge2 : q11EdgeS002G038082E2LogP4 = N3.frac (19649726869203288457696692033642296280825081951727571797331634158600036973230200198634177121) (201461882958534920118230268005121360713689184437972775175633839810518190227273925613229289934979681) := rfl
  have hBridge3 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt4 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge8 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge10 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge9.trans hBridge8
  have hInt11 : (201461882958534920118230268005121360713689184437972775175633839810518190227273925613229289934979681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (758998837893256003281593887762950831819274773854874303994116416277798918620641770635256361696308239030110005251343982920601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19649726869203288457696692033642296280825081951727571797331634158600036973230200198634177121 : Int) * (66579285397521297472569 : Int) * (758998837893256003281593887762950831819274773854874303994116416277798918620641770635256361696308239030110005251343982920601 : Int) = (1308264773208028385189490863686347505123814475670595363767768994543006289200634294173805824212676680336000384893849 : Int) * 201461882958534920118230268005121360713689184437972775175633839810518190227273925613229289934979681 * 3767456288738619003403321 := rfl
  have hBridge15 : (q11EdgeS002G038082E2LogP4 * (q11EdgeS002G038082E2LogY ^ 2)) = N3.frac (1308264773208028385189490863686347505123814475670595363767768994543006289200634294173805824212676680336000384893849) (758998837893256003281593887762950831819274773854874303994116416277798918620641770635256361696308239030110005251343982920601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (758998837893256003281593887762950831819274773854874303994116416277798918620641770635256361696308239030110005251343982920601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (758998837893256003281593887762950831819274773854874303994116416277798918620641770635256361696308239030110005251343982920601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1308264773208028385189490863686347505123814475670595363767768994543006289200634294173805824212676680336000384893849 : Int) * 758998837893256003281593887762950831819274773854874303994116416277798918620641770635256361696308239030110005251343982920601 = (1308264773208028385189490863686347505123814475670595363767768994543006289200634294173805824212676680336000384893849 : Int) * 758998837893256003281593887762950831819274773854874303994116416277798918620641770635256361696308239030110005251343982920601 := rfl
  have hBridge19 : (q11EdgeS002G038082E2LogP4 * (q11EdgeS002G038082E2LogY ^ 2)) = q11EdgeS002G038082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E2LogY ^ 2) 4 q11EdgeS002G038082E2LogP4 q11EdgeS002G038082E2LogP5 q11EdgeS002G038082E2LogP4_exact hBridge19
theorem q11EdgeS002G038082E2LogP6_exact : (q11EdgeS002G038082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082E2LogP6 := by
  have hBridge1 : q11EdgeS002G038082E2LogP6 = N3.frac (87103333710940796228932561321756246015536973653724564948778862422170178452974061196958834428821083743542947737138942263170427691054328081) (2859494944966250967585985066980456874902257598502138698120176853682194035175188960810885031868522411620111771964711183238118296691928645316322715921) := rfl
  have hBridge2 : q11EdgeS002G038082E2LogP5 = N3.frac (1308264773208028385189490863686347505123814475670595363767768994543006289200634294173805824212676680336000384893849) (758998837893256003281593887762950831819274773854874303994116416277798918620641770635256361696308239030110005251343982920601) := rfl
  have hBridge3 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hInt4 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge8 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge10 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge9.trans hBridge8
  have hInt11 : (758998837893256003281593887762950831819274773854874303994116416277798918620641770635256361696308239030110005251343982920601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2859494944966250967585985066980456874902257598502138698120176853682194035175188960810885031868522411620111771964711183238118296691928645316322715921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1308264773208028385189490863686347505123814475670595363767768994543006289200634294173805824212676680336000384893849 : Int) * (66579285397521297472569 : Int) * (2859494944966250967585985066980456874902257598502138698120176853682194035175188960810885031868522411620111771964711183238118296691928645316322715921 : Int) = (87103333710940796228932561321756246015536973653724564948778862422170178452974061196958834428821083743542947737138942263170427691054328081 : Int) * 758998837893256003281593887762950831819274773854874303994116416277798918620641770635256361696308239030110005251343982920601 * 3767456288738619003403321 := rfl
  have hBridge15 : (q11EdgeS002G038082E2LogP5 * (q11EdgeS002G038082E2LogY ^ 2)) = N3.frac (87103333710940796228932561321756246015536973653724564948778862422170178452974061196958834428821083743542947737138942263170427691054328081) (2859494944966250967585985066980456874902257598502138698120176853682194035175188960810885031868522411620111771964711183238118296691928645316322715921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2859494944966250967585985066980456874902257598502138698120176853682194035175188960810885031868522411620111771964711183238118296691928645316322715921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2859494944966250967585985066980456874902257598502138698120176853682194035175188960810885031868522411620111771964711183238118296691928645316322715921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87103333710940796228932561321756246015536973653724564948778862422170178452974061196958834428821083743542947737138942263170427691054328081 : Int) * 2859494944966250967585985066980456874902257598502138698120176853682194035175188960810885031868522411620111771964711183238118296691928645316322715921 = (87103333710940796228932561321756246015536973653724564948778862422170178452974061196958834428821083743542947737138942263170427691054328081 : Int) * 2859494944966250967585985066980456874902257598502138698120176853682194035175188960810885031868522411620111771964711183238118296691928645316322715921 := rfl
  have hBridge19 : (q11EdgeS002G038082E2LogP5 * (q11EdgeS002G038082E2LogY ^ 2)) = q11EdgeS002G038082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E2LogY ^ 2) 5 q11EdgeS002G038082E2LogP5 q11EdgeS002G038082E2LogP6 q11EdgeS002G038082E2LogP5_exact hBridge19
def q11EdgeS002G038082E2LogPositive : QI := ⟨((-56822455661 : Rat) / 34359738368), ((-1818318581131 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082E2LogPositive_exact : logPos q11EdgeS002G038082E2LogArgument q11EdgeS002G038082E2LogK = q11EdgeS002G038082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082E2LogArgument q11EdgeS002G038082E2LogK q11EdgeS002G038082E2LogDown q11EdgeS002G038082E2LogUp q11EdgeS002G038082E2LogY q11EdgeS002G038082E2LogH0 q11EdgeS002G038082E2LogP6 q11EdgeS002G038082E2LogPositive
    q11EdgeS002G038082E2LogDown_exact q11EdgeS002G038082E2LogUp_exact q11EdgeS002G038082E2LogY_exact q11EdgeS002G038082E2LogH0_exact q11EdgeS002G038082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E2LogDown = N3.frac (841482006613) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082E2LogUp = N3.frac (420741003307) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G038082E2LogY = N3.frac (-258029621163) (1940993634389) := rfl
  have hBridge7 : q11EdgeS002G038082E2LogH0 = N3.frac (293954397485064260983293283137185858883240412864598871973763487043888515243920847038124500980573213402451811828018838330201132) (292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385) := rfl
  have hBridge8 : q11EdgeS002G038082E2LogP6 = N3.frac (87103333710940796228932561321756246015536973653724564948778862422170178452974061196958834428821083743542947737138942263170427691054328081) (2859494944966250967585985066980456874902257598502138698120176853682194035175188960810885031868522411620111771964711183238118296691928645316322715921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (841482006613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 841482006612 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1940993634389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1940993634388 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-258029621163 : Int) * 1 < (0 : Int) * 1940993634389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258029621162 rfl
  have hBridge16 : q11EdgeS002G038082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G038082E2LogY) = N3.frac (258029621163) (1940993634389) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-258029621163) (1940993634389))
  have hInt18 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-258029621163 : Int) * (293954397485064260983293283137185858883240412864598871973763487043888515243920847038124500980573213402451811828018838330201132 : Int) * (567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765 : Int) = (-75848941822269051212229727720010563325563301981304158549347330637296412342795446700005335606045728276820195261346663363169141591553756516 : Int) * 1940993634389 * 292214552588903561263413646788736070250420787934126607037734820266952583668947081694573699253078672026592352021767433424431385 := rfl
  have hBridge22 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogH0) = N3.frac (-75848941822269051212229727720010563325563301981304158549347330637296412342795446700005335606045728276820195261346663363169141591553756516) (567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-75848941822269051212229727720010563325563301981304158549347330637296412342795446700005335606045728276820195261346663363169141591553756516 : Int) * (567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765 : Int) = (-151697883644538102424459455440021126651126603962608317098694661274592824685590893400010671212091456553640390522693326726338283183107513032 : Int) * 1 * 567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogH0)) = N3.frac (-151697883644538102424459455440021126651126603962608317098694661274592824685590893400010671212091456553640390522693326726338283183107513032) (567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2859494944966250967585985066980456874902257598502138698120176853682194035175188960810885031868522411620111771964711183238118296691928645316322715921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5550261485747017006522608989019078587652214095257757354253642993520036877510187327364151830518123403337819793872187558608067770297584777154386550920300983407269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (258029621163 : Int) * (87103333710940796228932561321756246015536973653724564948778862422170178452974061196958834428821083743542947737138942263170427691054328081 : Int) * (5550261485747017006522608989019078587652214095257757354253642993520036877510187327364151830518123403337819793872187558608067770297584777154386550920300983407269 : Int) = (22475240199468420599273047817728030709218033523890061437680398370254667718537002421316866375374745727053484652034269377660395304427433078791942778203 : Int) * 1940993634389 * 2859494944966250967585985066980456874902257598502138698120176853682194035175188960810885031868522411620111771964711183238118296691928645316322715921 := rfl
  have hBridge32 : ((-q11EdgeS002G038082E2LogY) * q11EdgeS002G038082E2LogP6) = N3.frac (22475240199468420599273047817728030709218033523890061437680398370254667718537002421316866375374745727053484652034269377660395304427433078791942778203) (5550261485747017006522608989019078587652214095257757354253642993520036877510187327364151830518123403337819793872187558608067770297584777154386550920300983407269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1940993634389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-258029621163 : Int) * (-258029621163 : Int) * (3767456288738619003403321 : Int) = (66579285397521297472569 : Int) * 1940993634389 * 1940993634389 := rfl
  have hBridge37 : (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) = N3.frac (66579285397521297472569) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G038082E2LogY ^ 2) = (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogY) := pow_two q11EdgeS002G038082E2LogY
  have hBridge39 : (q11EdgeS002G038082E2LogY ^ 2) = N3.frac (66579285397521297472569) (3767456288738619003403321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3767456288738619003403321 - (66579285397521297472569 : Int) * 1) * (3767456288738619003403321 : Int) = (3700877003341097705930752 : Int) * 1 * 3767456288738619003403321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G038082E2LogY ^ 2)) = N3.frac (3700877003341097705930752) (3767456288738619003403321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5550261485747017006522608989019078587652214095257757354253642993520036877510187327364151830518123403337819793872187558608067770297584777154386550920300983407269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3767456288738619003403321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5452176089349718848257180875448549284270049924563714100739268099392074163411697765186322041261760644056808101897184183585918462304355450592425365688674919907328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3700877003341097705930752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22475240199468420599273047817728030709218033523890061437680398370254667718537002421316866375374745727053484652034269377660395304427433078791942778203 : Int) * 3767456288738619003403321 * (5452176089349718848257180875448549284270049924563714100739268099392074163411697765186322041261760644056808101897184183585918462304355450592425365688674919907328 : Int) = (22475240199468420599273047817728030709218033523890061437680398370254667718537002421316866375374745727053484652034269377660395304427433078791942778203 : Int) * 5550261485747017006522608989019078587652214095257757354253642993520036877510187327364151830518123403337819793872187558608067770297584777154386550920300983407269 * (3700877003341097705930752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G038082E2LogY) * q11EdgeS002G038082E2LogP6) / ((1 : Rat) - (q11EdgeS002G038082E2LogY ^ 2))) = N3.frac (22475240199468420599273047817728030709218033523890061437680398370254667718537002421316866375374745727053484652034269377660395304427433078791942778203) (5452176089349718848257180875448549284270049924563714100739268099392074163411697765186322041261760644056808101897184183585918462304355450592425365688674919907328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5452176089349718848257180875448549284270049924563714100739268099392074163411697765186322041261760644056808101897184183585918462304355450592425365688674919907328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2726088044674859424128590437724274642135024962281857050369634049696037081705848882593161020630880322028404050948592091792959231152177725296212682844337459953664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22475240199468420599273047817728030709218033523890061437680398370254667718537002421316866375374745727053484652034269377660395304427433078791942778203 : Int) * (2726088044674859424128590437724274642135024962281857050369634049696037081705848882593161020630880322028404050948592091792959231152177725296212682844337459953664 : Int) = (22475240199468420599273047817728030709218033523890061437680398370254667718537002421316866375374745727053484652034269377660395304427433078791942778203 : Int) * 1 * 5452176089349718848257180875448549284270049924563714100739268099392074163411697765186322041261760644056808101897184183585918462304355450592425365688674919907328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G038082E2LogY) * q11EdgeS002G038082E2LogP6) / ((1 : Rat) - (q11EdgeS002G038082E2LogY ^ 2)))) = N3.frac (22475240199468420599273047817728030709218033523890061437680398370254667718537002421316866375374745727053484652034269377660395304427433078791942778203) (2726088044674859424128590437724274642135024962281857050369634049696037081705848882593161020630880322028404050948592091792959231152177725296212682844337459953664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G038082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G038082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G038082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G038082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((420741003307 : Int) * 1099511627776 - (841482006613 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G038082E2LogUp - q11EdgeS002G038082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (841482006613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (841482006613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (841482006613 : Int) = (1 : Int) * 1099511627776 * (841482006613 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G038082E2LogUp - q11EdgeS002G038082E2LogDown) / q11EdgeS002G038082E2LogDown) = N3.frac (1) (841482006613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2726088044674859424128590437724274642135024962281857050369634049696037081705848882593161020630880322028404050948592091792959231152177725296212682844337459953664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-151697883644538102424459455440021126651126603962608317098694661274592824685590893400010671212091456553640390522693326726338283183107513032 : Int) * 2726088044674859424128590437724274642135024962281857050369634049696037081705848882593161020630880322028404050948592091792959231152177725296212682844337459953664 - (22475240199468420599273047817728030709218033523890061437680398370254667718537002421316866375374745727053484652034269377660395304427433078791942778203 : Int) * 567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765) * (1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640 : Int) = (-280707604526445312439616659162638432150433447407363921204682546102355891812785188836984842988621888170490303879878279828972679488304874062825801889693135734388187 : Int) * 567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765 * 2726088044674859424128590437724274642135024962281857050369634049696037081705848882593161020630880322028404050948592091792959231152177725296212682844337459953664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082E2LogY) * q11EdgeS002G038082E2LogP6) / ((1 : Rat) - (q11EdgeS002G038082E2LogY ^ 2))))) = N3.frac (-280707604526445312439616659162638432150433447407363921204682546102355891812785188836984842988621888170490303879878279828972679488304874062825801889693135734388187) (1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G038082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (100092305870039069966269237377533506128500424430705543936949644959733417173075849513851832670487301252454334222336574110058718108519403861908138551241867264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-280707604526445312439616659162638432150433447407363921204682546102355891812785188836984842988621888170490303879878279828972679488304874062825801889693135734388187 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640) * (100092305870039069966269237377533506128500424430705543936949644959733417173075849513851832670487301252454334222336574110058718108519403861908138551241867264000000000000000000000 : Int) = (-165527762504801860194517295164771908882001242599549780125636484625397889537409538499605034196850869566037973363924495989614565804081804500517685179544044222794479097373159481579 : Int) * 1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082E2LogY) * q11EdgeS002G038082E2LogP6) / ((1 : Rat) - (q11EdgeS002G038082E2LogY ^ 2))))) + ((q11EdgeS002G038082E2LogK : Rat) * L2.hi)) = N3.frac (-165527762504801860194517295164771908882001242599549780125636484625397889537409538499605034196850869566037973363924495989614565804081804500517685179544044222794479097373159481579) (100092305870039069966269237377533506128500424430705543936949644959733417173075849513851832670487301252454334222336574110058718108519403861908138551241867264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2726088044674859424128590437724274642135024962281857050369634049696037081705848882593161020630880322028404050948592091792959231152177725296212682844337459953664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-151697883644538102424459455440021126651126603962608317098694661274592824685590893400010671212091456553640390522693326726338283183107513032 : Int) * 2726088044674859424128590437724274642135024962281857050369634049696037081705848882593161020630880322028404050948592091792959231152177725296212682844337459953664 + (22475240199468420599273047817728030709218033523890061437680398370254667718537002421316866375374745727053484652034269377660395304427433078791942778203 : Int) * 567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765) * (1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640 : Int) = (-280707604509139377486025975301198185330782863761266035391287198795341985067689094693711351124207901061451749670047096646906292067506369678416678419023339795171877 : Int) * 567186586450891492409298370857129163863061866528817442116638134055967990565123204099265897373245426314237237405682042641807669956906898765 * 2726088044674859424128590437724274642135024962281857050369634049696037081705848882593161020630880322028404050948592091792959231152177725296212682844337459953664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082E2LogY) * q11EdgeS002G038082E2LogP6) / ((1 : Rat) - (q11EdgeS002G038082E2LogY ^ 2))))) = N3.frac (-280707604509139377486025975301198185330782863761266035391287198795341985067689094693711351124207901061451749670047096646906292067506369678416678419023339795171877) (1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (841482006613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-280707604509139377486025975301198185330782863761266035391287198795341985067689094693711351124207901061451749670047096646906292067506369678416678419023339795171877 : Int) * 841482006613 + (1 : Int) * 1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640) * (1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640 : Int) = (-280707604507892120992183309998187590131224489746679321412834212962153974160431829360924130275661556016036744787409668548938782431553196489405797466952961406978597 : Int) * 1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640 * 841482006613 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082E2LogY) * q11EdgeS002G038082E2LogP6) / ((1 : Rat) - (q11EdgeS002G038082E2LogY ^ 2))))) + ((q11EdgeS002G038082E2LogUp - q11EdgeS002G038082E2LogDown) / q11EdgeS002G038082E2LogDown)) = N3.frac (-280707604507892120992183309998187590131224489746679321412834212962153974160431829360924130275661556016036744787409668548938782431553196489405797466952961406978597) (1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G038082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (100092305870039069966269237377533506128500424430705543936949644959733417173075849513851832670487301252454334222336574110058718108519403861908138551241867264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-280707604507892120992183309998187590131224489746679321412834212962153974160431829360924130275661556016036744787409668548938782431553196489405797466952961406978597 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640) * (100092305870039069966269237377533506128500424430705543936949644959733417173075849513851832670487301252454334222336574110058718108519403861908138551241867264000000000000000000000 : Int) = (-165527762503032489977238582228480168104433572511951714628591701761670420323815294716195280276689256502793125772681287187582498679144547355198644592049446675655533158710617153301 : Int) * 1049543897199820878289507318523845737221984610478514964392309109132974276456751819798366992942888923980935559615207955340289303993588424239041882895069922082160640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082E2LogY) * q11EdgeS002G038082E2LogP6) / ((1 : Rat) - (q11EdgeS002G038082E2LogY ^ 2))))) + ((q11EdgeS002G038082E2LogUp - q11EdgeS002G038082E2LogDown) / q11EdgeS002G038082E2LogDown)) + ((q11EdgeS002G038082E2LogK : Rat) * L2.lo)) = N3.frac (-165527762503032489977238582228480168104433572511951714628591701761670420323815294716195280276689256502793125772681287187582498679144547355198644592049446675655533158710617153301) (100092305870039069966269237377533506128500424430705543936949644959733417173075849513851832670487301252454334222336574110058718108519403861908138551241867264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (100092305870039069966269237377533506128500424430705543936949644959733417173075849513851832670487301252454334222336574110058718108519403861908138551241867264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1818318581152 : Int) * 100092305870039069966269237377533506128500424430705543936949644959733417173075849513851832670487301252454334222336574110058718108519403861908138551241867264000000000000000000000 ≤ (-165527762504801860194517295164771908882001242599549780125636484625397889537409538499605034196850869566037973363924495989614565804081804500517685179544044222794479097373159481579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67610289045845009938794558306849781184649523053209571526984169355588181654461468891744348120886740435083720896970164405480422218073163419562050164709692269230212717025423261696 rfl
  have hInt115 : (-165527762504801860194517295164771908882001242599549780125636484625397889537409538499605034196850869566037973363924495989614565804081804500517685179544044222794479097373159481579 : Int) * 1099511627776 < ((-1818318581152 : Int)+1) * 100092305870039069966269237377533506128500424430705543936949644959733417173075849513851832670487301252454334222336574110058718108519403861908138551241867264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32482016824194060027474679070683724943850901377495972409965475604145235518614380622107484549600560817370613325366409704578295890446240442346088386532174994769787282974576738303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082E2LogY) * q11EdgeS002G038082E2LogP6) / ((1 : Rat) - (q11EdgeS002G038082E2LogY ^ 2))))) + ((q11EdgeS002G038082E2LogK : Rat) * L2.hi))) = N3.frac (-1818318581152) 1099511627776 := root129_rdn_cert (-1818318581152 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (100092305870039069966269237377533506128500424430705543936949644959733417173075849513851832670487301252454334222336574110058718108519403861908138551241867264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1818318581131 : Int)-1) * 100092305870039069966269237377533506128500424430705543936949644959733417173075849513851832670487301252454334222336574110058718108519403861908138551241867264000000000000000000000 < (-165527762503032489977238582228480168104433572511951714628591701761670420323815294716195280276689256502793125772681287187582498679144547355198644592049446675655533158710617153301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11207299383556072269770298324244542621334539123470416853451732044853448073571794967200018869348726878850229877967743294166025766110381384195577800631687652946380440470158311423 rfl
  have hInt119 : (-165527762503032489977238582228480168104433572511951714628591701761670420323815294716195280276689256502793125772681287187582498679144547355198644592049446675655533158710617153301 : Int) * 1099511627776 ≤ (-1818318581131 : Int) * 100092305870039069966269237377533506128500424430705543936949644959733417173075849513851832670487301252454334222336574110058718108519403861908138551241867264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88885006486482997696498939053288963507165885307235127083497912914879969099504054546651813801138574373604104344368830815892692342409022477712560750610179611053619559529841688576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082E2LogY) * q11EdgeS002G038082E2LogP6) / ((1 : Rat) - (q11EdgeS002G038082E2LogY ^ 2))))) + ((q11EdgeS002G038082E2LogUp - q11EdgeS002G038082E2LogDown) / q11EdgeS002G038082E2LogDown)) + ((q11EdgeS002G038082E2LogK : Rat) * L2.lo))) = N3.frac (-1818318581131) 1099511627776 := root129_rup_cert (-1818318581131 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G038082E2LogPositive.lo = N3.frac (-56822455661) (34359738368) := rfl
  have hBridge122 : q11EdgeS002G038082E2LogPositive.hi = N3.frac (-1818318581131) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1818318581152 : Int) * 34359738368 = (-56822455661 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082E2LogY) * q11EdgeS002G038082E2LogP6) / ((1 : Rat) - (q11EdgeS002G038082E2LogY ^ 2))))) + ((q11EdgeS002G038082E2LogK : Rat) * L2.hi))) = q11EdgeS002G038082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1818318581131 : Int) * 1099511627776 = (-1818318581131 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G038082E2LogY * q11EdgeS002G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082E2LogY) * q11EdgeS002G038082E2LogP6) / ((1 : Rat) - (q11EdgeS002G038082E2LogY ^ 2))))) + ((q11EdgeS002G038082E2LogUp - q11EdgeS002G038082E2LogDown) / q11EdgeS002G038082E2LogDown)) + ((q11EdgeS002G038082E2LogK : Rat) * L2.lo))) = q11EdgeS002G038082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G038082E2LogValue : QI := ⟨((-56822455661 : Rat) / 34359738368), ((-1818318581131 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082E2LogValue_exact : logI q11EdgeS002G038082E2LogArgument = q11EdgeS002G038082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082E2LogArgument q11EdgeS002G038082E2LogK q11EdgeS002G038082E2LogPositive q11EdgeS002G038082E2LogValue q11EdgeS002G038082E2LogK_exact q11EdgeS002G038082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E2LogArgument = N3.frac (303941561479210550778148135669100684404481) (1588565309224051698690396527212512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt7 : (0 : Int) * 1588565309224051698690396527212512025000000 < (303941561479210550778148135669100684404481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303941561479210550778148135669100684404480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082E2LogPositive.lo = N3.frac (-56822455661) (34359738368) := rfl
  have hBridge10 : q11EdgeS002G038082E2LogPositive.hi = N3.frac (-1818318581131) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G038082E2LogValue.lo = N3.frac (-56822455661) (34359738368) := rfl
  have hBridge12 : q11EdgeS002G038082E2LogValue.hi = N3.frac (-1818318581131) (1099511627776) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-56822455661 : Int) * 34359738368 = (-56822455661 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS002G038082E2LogPositive.lo = q11EdgeS002G038082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1818318581131 : Int) * 1099511627776 = (-1818318581131 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G038082E2LogPositive.hi = q11EdgeS002G038082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082E2AtanMagnitude : Rat := ((485674471237614375809 : Rat) / 260886698525000000000)
def q11EdgeS002G038082E2AtanReduced : Rat := ((260886698525000000000 : Rat) / 485674471237614375809)
def q11EdgeS002G038082E2AtanRatio : Rat := ((36098925812385624191 : Rat) / 1232235641000228751618)
def q11EdgeS002G038082E2AtanDown : Rat := ((32210713081 : Rat) / 1099511627776)
def q11EdgeS002G038082E2AtanUp : Rat := ((16105356541 : Rat) / 549755813888)
def q11EdgeS002G038082E2AtanIndex : Nat := 2
theorem q11EdgeS002G038082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082E2AtanArgument = q11EdgeS002G038082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082E2AtanArgument = N3.frac (485674471237614375809) (260886698525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (0 : Int) * 260886698525000000000 ≤ (485674471237614375809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485674471237614375809 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082E2AtanMagnitude = N3.frac (485674471237614375809) (260886698525000000000) := rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (485674471237614375809 : Int) * 260886698525000000000 = (485674471237614375809 : Int) * 260886698525000000000 := rfl
  have hBridge11 : q11EdgeS002G038082E2AtanArgument = q11EdgeS002G038082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082E2AtanMagnitude = q11EdgeS002G038082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G038082E2AtanMagnitude = N3.frac (485674471237614375809) (260886698525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (1 : Int) * 260886698525000000000 < (485674471237614375809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224787772712614375808 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (485674471237614375809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (485674471237614375809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 260886698525000000000 * (485674471237614375809 : Int) = (260886698525000000000 : Int) * 1 * (485674471237614375809 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082E2AtanMagnitude) = N3.frac (260886698525000000000) (485674471237614375809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082E2AtanReduced = N3.frac (260886698525000000000) (485674471237614375809) := rfl
  have hInt14 : (485674471237614375809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (485674471237614375809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260886698525000000000 : Int) * 485674471237614375809 = (260886698525000000000 : Int) * 485674471237614375809 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082E2AtanMagnitude) = q11EdgeS002G038082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082E2AtanIndex_exact : atIdx q11EdgeS002G038082E2AtanReduced = q11EdgeS002G038082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G038082E2AtanReduced = N3.frac (260886698525000000000) (485674471237614375809) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (485674471237614375809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485674471237614375808 rfl
  have hInt12 : (1 : Int) * 485674471237614375809 ≤ (260886698525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1601419116962385624191 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G038082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (485674471237614375809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485674471237614375808 rfl
  have hInt24 : (3 : Int) * 485674471237614375809 ≤ (260886698525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 630070174487156872573 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G038082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (485674471237614375809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485674471237614375808 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (260886698525000000000 : Int) * 8 < (5 : Int) * 485674471237614375809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341278767988071879044 rfl
  have hBridge37 : q11EdgeS002G038082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G038082E2AtanIndex]
theorem q11EdgeS002G038082E2AtanRatio_exact : (q11EdgeS002G038082E2AtanReduced - (q11EdgeS002G038082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082E2AtanReduced * ((q11EdgeS002G038082E2AtanIndex : Rat) / 4)) = q11EdgeS002G038082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G038082E2AtanReduced = N3.frac (260886698525000000000) (485674471237614375809) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G038082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G038082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G038082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (485674471237614375809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (971348942475228751618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((260886698525000000000 : Int) * 2 - (1 : Int) * 485674471237614375809) * (971348942475228751618 : Int) = (36098925812385624191 : Int) * 485674471237614375809 * 2 := rfl
  have hBridge16 : (q11EdgeS002G038082E2AtanReduced - ((q11EdgeS002G038082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (36098925812385624191) (971348942475228751618) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (485674471237614375809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (485674471237614375809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260886698525000000000 : Int) * (1 : Int) * (485674471237614375809 : Int) = (130443349262500000000 : Int) * 485674471237614375809 * 2 := rfl
  have hBridge22 : (q11EdgeS002G038082E2AtanReduced * ((q11EdgeS002G038082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (130443349262500000000) (485674471237614375809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (485674471237614375809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (485674471237614375809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 485674471237614375809 + (130443349262500000000 : Int) * 1) * (485674471237614375809 : Int) = (616117820500114375809 : Int) * 1 * 485674471237614375809 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082E2AtanReduced * ((q11EdgeS002G038082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (616117820500114375809) (485674471237614375809) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (971348942475228751618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (485674471237614375809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1232235641000228751618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (616117820500114375809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (36098925812385624191 : Int) * 485674471237614375809 * (1232235641000228751618 : Int) = (36098925812385624191 : Int) * 971348942475228751618 * (616117820500114375809 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082E2AtanReduced - ((q11EdgeS002G038082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082E2AtanReduced * ((q11EdgeS002G038082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (36098925812385624191) (1232235641000228751618) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082E2AtanRatio = N3.frac (36098925812385624191) (1232235641000228751618) := rfl
  have hInt35 : (1232235641000228751618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1232235641000228751618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (36098925812385624191 : Int) * 1232235641000228751618 = (36098925812385624191 : Int) * 1232235641000228751618 := rfl
  have hBridge38 : ((q11EdgeS002G038082E2AtanReduced - ((q11EdgeS002G038082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082E2AtanReduced * ((q11EdgeS002G038082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082E2AtanDown_exact : rdn q11EdgeS002G038082E2AtanRatio = q11EdgeS002G038082E2AtanDown := by
  have hBridge1 : q11EdgeS002G038082E2AtanRatio = N3.frac (36098925812385624191) (1232235641000228751618) := rfl
  have hInt2 : 0 < (1232235641000228751618 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32210713081 : Int) * 1232235641000228751618 ≤ (36098925812385624191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 500692662334000614158 rfl
  have hInt4 : (36098925812385624191 : Int) * 1099511627776 < ((32210713081 : Int)+1) * 1232235641000228751618 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731542978666228137459 rfl
  have hBridge5 : (rdn q11EdgeS002G038082E2AtanRatio) = N3.frac (32210713081) 1099511627776 := root129_rdn_cert (32210713081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32210713081 : Int) * 1099511627776 = (32210713081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082E2AtanRatio) = q11EdgeS002G038082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082E2AtanUp_exact : rup q11EdgeS002G038082E2AtanRatio = q11EdgeS002G038082E2AtanUp := by
  have hBridge1 : q11EdgeS002G038082E2AtanRatio = N3.frac (36098925812385624191) (1232235641000228751618) := rfl
  have hInt2 : 0 < (1232235641000228751618 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32210713082 : Int)-1) * 1232235641000228751618 < (36098925812385624191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500692662334000614157 rfl
  have hInt4 : (36098925812385624191 : Int) * 1099511627776 ≤ (32210713082 : Int) * 1232235641000228751618 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 731542978666228137460 rfl
  have hBridge5 : (rup q11EdgeS002G038082E2AtanRatio) = N3.frac (32210713082) 1099511627776 := root129_rup_cert (32210713082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082E2AtanUp = N3.frac (16105356541) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32210713082 : Int) * 549755813888 = (16105356541 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082E2AtanRatio) = q11EdgeS002G038082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082E2AtanH0 : Rat := ((8944937490750067699655981305727666475883696465619357766558264353637803033311167916766821657801921996199035481619269171850613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G038082E2AtanH1 : Rat := ((2465795427000906700102291400515907957507841381521722963644958070523305484194469131672285029585981307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G038082E2AtanH2 : Rat := ((1223674922402486713763328691292651714136329864409360063097442248435232927893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G038082E2AtanH3 : Rat := ((144592149055785109091254855178652307287732075505375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G038082E2AtanH4 : Rat := ((13288846245426242381154887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G038082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082E2AtanP1 : Rat := ((1037530037186504512561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G038082E2AtanP2 : Rat := ((1076468578064229436670946522719616206778721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G038082E2AtanP3 : Rat := ((1116868483829083603244798190578687243415245982660938144092014481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G038082E2AtanP4 : Rat := ((1158784599559624024721955134987127031564741017602733720006590842175318939711458395841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G038082E2AtanP5 : Rat := ((1202273828672245454979920279902727159588750999920550852421786809916927298732904538516470270219756694658801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G038082E2AtanP6 : Rat := ((1247395210170675982159762886674904568134918543125032185432541694956759942540876185717516118458263099357927180594993192713699361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G038082E2AtanH6_exact : hsum (-q11EdgeS002G038082E2AtanDown ^ 2) 6 0 = q11EdgeS002G038082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge8 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (-1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082E2AtanH5_exact : hsum (-q11EdgeS002G038082E2AtanDown ^ 2) 5 1 = q11EdgeS002G038082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge8 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (-1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1037530037186504512561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH6)) = q11EdgeS002G038082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082E2AtanDown ^ 2) 5 0 q11EdgeS002G038082E2AtanH6 q11EdgeS002G038082E2AtanH5 q11EdgeS002G038082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d02927af1e9580c1 : q11EdgeS002G038082E2AtanH4 = N3.frac (13288846245426242381154887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanH4_exact : hsum (-q11EdgeS002G038082E2AtanDown ^ 2) 4 2 = q11EdgeS002G038082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge8 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (-1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E2AtanH4 = N3.frac (13288846245426242381154887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d02927af1e9580c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1037530037186504512561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1037530037186504512561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH5) = N3.frac (-1037530037186504512561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1037530037186504512561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288846245426242381154887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH5)) = N3.frac (13288846245426242381154887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288846245426242381154887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288846245426242381154887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH5)) = q11EdgeS002G038082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082E2AtanDown ^ 2) 4 1 q11EdgeS002G038082E2AtanH5 q11EdgeS002G038082E2AtanH4 q11EdgeS002G038082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4199a404e06af3c : q11EdgeS002G038082E2AtanH3 = N3.frac (144592149055785109091254855178652307287732075505375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanH3_exact : hsum (-q11EdgeS002G038082E2AtanDown ^ 2) 3 3 = q11EdgeS002G038082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge8 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (-1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E2AtanH3 = N3.frac (144592149055785109091254855178652307287732075505375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4199a404e06af3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082E2AtanH4 = N3.frac (13288846245426242381154887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d02927af1e9580c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1037530037186504512561 : Int) * (13288846245426242381154887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-13787577139182830129991894322815951172178035607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH4) = N3.frac (-13787577139182830129991894322815951172178035607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-13787577139182830129991894322815951172178035607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144592149055785109091254855178652307287732075505375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH4)) = N3.frac (144592149055785109091254855178652307287732075505375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144592149055785109091254855178652307287732075505375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144592149055785109091254855178652307287732075505375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH4)) = q11EdgeS002G038082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082E2AtanDown ^ 2) 3 2 q11EdgeS002G038082E2AtanH4 q11EdgeS002G038082E2AtanH3 q11EdgeS002G038082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_97ccd7f1842196c3 : q11EdgeS002G038082E2AtanH2 = N3.frac (1223674922402486713763328691292651714136329864409360063097442248435232927893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanH2_exact : hsum (-q11EdgeS002G038082E2AtanDown ^ 2) 2 4 = q11EdgeS002G038082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge8 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (-1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E2AtanH2 = N3.frac (1223674922402486713763328691292651714136329864409360063097442248435232927893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97ccd7f1842196c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082E2AtanH3 = N3.frac (144592149055785109091254855178652307287732075505375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4199a404e06af3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1037530037186504512561 : Int) * (144592149055785109091254855178652307287732075505375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-150018697786725327579295344438163466423295225088774976166169812110515375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH3) = N3.frac (-150018697786725327579295344438163466423295225088774976166169812110515375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-150018697786725327579295344438163466423295225088774976166169812110515375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223674922402486713763328691292651714136329864409360063097442248435232927893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH3)) = N3.frac (1223674922402486713763328691292651714136329864409360063097442248435232927893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223674922402486713763328691292651714136329864409360063097442248435232927893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223674922402486713763328691292651714136329864409360063097442248435232927893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH3)) = q11EdgeS002G038082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082E2AtanDown ^ 2) 2 3 q11EdgeS002G038082E2AtanH3 q11EdgeS002G038082E2AtanH2 q11EdgeS002G038082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5909d3cc0eeb06fb : q11EdgeS002G038082E2AtanH1 = N3.frac (2465795427000906700102291400515907957507841381521722963644958070523305484194469131672285029585981307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanH1_exact : hsum (-q11EdgeS002G038082E2AtanDown ^ 2) 1 5 = q11EdgeS002G038082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge8 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (-1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E2AtanH1 = N3.frac (2465795427000906700102291400515907957507841381521722963644958070523305484194469131672285029585981307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5909d3cc0eeb06fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082E2AtanH2 = N3.frac (1223674922402486713763328691292651714136329864409360063097442248435232927893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97ccd7f1842196c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1037530037186504512561 : Int) * (1223674922402486713763328691292651714136329864409360063097442248435232927893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1269599487744445063958670109924734858282341800210985643874986511358299082170703604236180825763973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH2) = N3.frac (-1269599487744445063958670109924734858282341800210985643874986511358299082170703604236180825763973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1269599487744445063958670109924734858282341800210985643874986511358299082170703604236180825763973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465795427000906700102291400515907957507841381521722963644958070523305484194469131672285029585981307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH2)) = N3.frac (2465795427000906700102291400515907957507841381521722963644958070523305484194469131672285029585981307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465795427000906700102291400515907957507841381521722963644958070523305484194469131672285029585981307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465795427000906700102291400515907957507841381521722963644958070523305484194469131672285029585981307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH2)) = q11EdgeS002G038082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082E2AtanDown ^ 2) 1 4 q11EdgeS002G038082E2AtanH2 q11EdgeS002G038082E2AtanH1 q11EdgeS002G038082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cb9ff6838d77cd52 : q11EdgeS002G038082E2AtanH0 = N3.frac (8944937490750067699655981305727666475883696465619357766558264353637803033311167916766821657801921996199035481619269171850613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanH0_exact : hsum (-q11EdgeS002G038082E2AtanDown ^ 2) 0 6 = q11EdgeS002G038082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge8 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (-1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082E2AtanH0 = N3.frac (8944937490750067699655981305727666475883696465619357766558264353637803033311167916766821657801921996199035481619269171850613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb9ff6838d77cd52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082E2AtanH1 = N3.frac (2465795427000906700102291400515907957507841381521722963644958070523305484194469131672285029585981307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5909d3cc0eeb06fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1037530037186504512561 : Int) * (2465795427000906700102291400515907957507841381521722963644958070523305484194469131672285029585981307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2558336821070563501778625262769668668734106533901705399970316775540976977186822624899491313755589726369009266300892697227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH1) = N3.frac (-2558336821070563501778625262769668668734106533901705399970316775540976977186822624899491313755589726369009266300892697227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2558336821070563501778625262769668668734106533901705399970316775540976977186822624899491313755589726369009266300892697227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944937490750067699655981305727666475883696465619357766558264353637803033311167916766821657801921996199035481619269171850613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH1)) = N3.frac (8944937490750067699655981305727666475883696465619357766558264353637803033311167916766821657801921996199035481619269171850613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944937490750067699655981305727666475883696465619357766558264353637803033311167916766821657801921996199035481619269171850613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944937490750067699655981305727666475883696465619357766558264353637803033311167916766821657801921996199035481619269171850613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082E2AtanDown ^ 2)) * q11EdgeS002G038082E2AtanH1)) = q11EdgeS002G038082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082E2AtanDown ^ 2) 0 5 q11EdgeS002G038082E2AtanH1 q11EdgeS002G038082E2AtanH0 q11EdgeS002G038082E2AtanH1_exact hBridge33
theorem q11EdgeS002G038082E2AtanP0_exact : (q11EdgeS002G038082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G038082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_16be28ccb7e6e73f : q11EdgeS002G038082E2AtanP1 = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanP1_exact : (q11EdgeS002G038082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G038082E2AtanP1 = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16be28ccb7e6e73f
  have hBridge2 : q11EdgeS002G038082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge10 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1037530037186504512561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E2AtanP0 * (q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1037530037186504512561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1037530037186504512561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082E2AtanP0 * (q11EdgeS002G038082E2AtanDown ^ 2)) = q11EdgeS002G038082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E2AtanDown ^ 2) 0 q11EdgeS002G038082E2AtanP0 q11EdgeS002G038082E2AtanP1 q11EdgeS002G038082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b8c9f69d14a3ab1 : q11EdgeS002G038082E2AtanP2 = N3.frac (1076468578064229436670946522719616206778721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanP2_exact : (q11EdgeS002G038082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G038082E2AtanP2 = N3.frac (1076468578064229436670946522719616206778721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b8c9f69d14a3ab1
  have hBridge2 : q11EdgeS002G038082E2AtanP1 = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16be28ccb7e6e73f
  have hBridge3 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge10 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1037530037186504512561 : Int) * (1037530037186504512561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1076468578064229436670946522719616206778721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E2AtanP1 * (q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (1076468578064229436670946522719616206778721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1076468578064229436670946522719616206778721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1076468578064229436670946522719616206778721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082E2AtanP1 * (q11EdgeS002G038082E2AtanDown ^ 2)) = q11EdgeS002G038082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E2AtanDown ^ 2) 1 q11EdgeS002G038082E2AtanP1 q11EdgeS002G038082E2AtanP2 q11EdgeS002G038082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e0b983dd346b8473 : q11EdgeS002G038082E2AtanP3 = N3.frac (1116868483829083603244798190578687243415245982660938144092014481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanP3_exact : (q11EdgeS002G038082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G038082E2AtanP3 = N3.frac (1116868483829083603244798190578687243415245982660938144092014481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0b983dd346b8473
  have hBridge2 : q11EdgeS002G038082E2AtanP2 = N3.frac (1076468578064229436670946522719616206778721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b8c9f69d14a3ab1
  have hBridge3 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge10 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1076468578064229436670946522719616206778721 : Int) * (1037530037186504512561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1116868483829083603244798190578687243415245982660938144092014481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E2AtanP2 * (q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (1116868483829083603244798190578687243415245982660938144092014481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1116868483829083603244798190578687243415245982660938144092014481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1116868483829083603244798190578687243415245982660938144092014481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082E2AtanP2 * (q11EdgeS002G038082E2AtanDown ^ 2)) = q11EdgeS002G038082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E2AtanDown ^ 2) 2 q11EdgeS002G038082E2AtanP2 q11EdgeS002G038082E2AtanP3 q11EdgeS002G038082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_76b49328b79c4507 : q11EdgeS002G038082E2AtanP4 = N3.frac (1158784599559624024721955134987127031564741017602733720006590842175318939711458395841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanP4_exact : (q11EdgeS002G038082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G038082E2AtanP4 = N3.frac (1158784599559624024721955134987127031564741017602733720006590842175318939711458395841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_76b49328b79c4507
  have hBridge2 : q11EdgeS002G038082E2AtanP3 = N3.frac (1116868483829083603244798190578687243415245982660938144092014481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0b983dd346b8473
  have hBridge3 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge10 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1116868483829083603244798190578687243415245982660938144092014481 : Int) * (1037530037186504512561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1158784599559624024721955134987127031564741017602733720006590842175318939711458395841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E2AtanP3 * (q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (1158784599559624024721955134987127031564741017602733720006590842175318939711458395841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1158784599559624024721955134987127031564741017602733720006590842175318939711458395841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1158784599559624024721955134987127031564741017602733720006590842175318939711458395841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082E2AtanP3 * (q11EdgeS002G038082E2AtanDown ^ 2)) = q11EdgeS002G038082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E2AtanDown ^ 2) 3 q11EdgeS002G038082E2AtanP3 q11EdgeS002G038082E2AtanP4 q11EdgeS002G038082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_96ad357abb59a5df : q11EdgeS002G038082E2AtanP5 = N3.frac (1202273828672245454979920279902727159588750999920550852421786809916927298732904538516470270219756694658801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanP5_exact : (q11EdgeS002G038082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G038082E2AtanP5 = N3.frac (1202273828672245454979920279902727159588750999920550852421786809916927298732904538516470270219756694658801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96ad357abb59a5df
  have hBridge2 : q11EdgeS002G038082E2AtanP4 = N3.frac (1158784599559624024721955134987127031564741017602733720006590842175318939711458395841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_76b49328b79c4507
  have hBridge3 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge10 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1158784599559624024721955134987127031564741017602733720006590842175318939711458395841 : Int) * (1037530037186504512561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1202273828672245454979920279902727159588750999920550852421786809916927298732904538516470270219756694658801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E2AtanP4 * (q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (1202273828672245454979920279902727159588750999920550852421786809916927298732904538516470270219756694658801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1202273828672245454979920279902727159588750999920550852421786809916927298732904538516470270219756694658801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1202273828672245454979920279902727159588750999920550852421786809916927298732904538516470270219756694658801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082E2AtanP4 * (q11EdgeS002G038082E2AtanDown ^ 2)) = q11EdgeS002G038082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E2AtanDown ^ 2) 4 q11EdgeS002G038082E2AtanP4 q11EdgeS002G038082E2AtanP5 q11EdgeS002G038082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_031a2d8022df625b : q11EdgeS002G038082E2AtanP6 = N3.frac (1247395210170675982159762886674904568134918543125032185432541694956759942540876185717516118458263099357927180594993192713699361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanP6_exact : (q11EdgeS002G038082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G038082E2AtanP6 = N3.frac (1247395210170675982159762886674904568134918543125032185432541694956759942540876185717516118458263099357927180594993192713699361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_031a2d8022df625b
  have hBridge2 : q11EdgeS002G038082E2AtanP5 = N3.frac (1202273828672245454979920279902727159588750999920550852421786809916927298732904538516470270219756694658801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96ad357abb59a5df
  have hBridge3 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32210713081 : Int) * (32210713081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1037530037186504512561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082E2AtanDown ^ 2) = (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanDown) := pow_two q11EdgeS002G038082E2AtanDown
  have hBridge10 : (q11EdgeS002G038082E2AtanDown ^ 2) = N3.frac (1037530037186504512561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1202273828672245454979920279902727159588750999920550852421786809916927298732904538516470270219756694658801 : Int) * (1037530037186504512561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1247395210170675982159762886674904568134918543125032185432541694956759942540876185717516118458263099357927180594993192713699361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082E2AtanP5 * (q11EdgeS002G038082E2AtanDown ^ 2)) = N3.frac (1247395210170675982159762886674904568134918543125032185432541694956759942540876185717516118458263099357927180594993192713699361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1247395210170675982159762886674904568134918543125032185432541694956759942540876185717516118458263099357927180594993192713699361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1247395210170675982159762886674904568134918543125032185432541694956759942540876185717516118458263099357927180594993192713699361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082E2AtanP5 * (q11EdgeS002G038082E2AtanDown ^ 2)) = q11EdgeS002G038082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082E2AtanDown ^ 2) 5 q11EdgeS002G038082E2AtanP5 q11EdgeS002G038082E2AtanP6 q11EdgeS002G038082E2AtanP5_exact hBridge19
def q11EdgeS002G038082E2AtanSeries : QI := ⟨((4528148434216692433612853388107312374232205843499713776939171384080202765053724631212807697502222219671265785921790160918907414955708566374640439985171864611999 : Rat) / (45045 * 2 ^ 520)), ((4528148434357311597340281118418906287559319379268705627604558039645708562558685360916517860989848395985934373689712375946775131301697634846962312370973511390049 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G038082E2AtanShifted : QI := ⟨((7268316314083145324023895987218275245701277934862527007303261070805365478069433923540176517763038944722292827606205760102140669666871364367953900334901841966194664086946788463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1453663262819311162504555658770480869502972135825736879758864981039448785951793575116421849875157606692501605554099425054377869050701079821250519606327545229029923619242282781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G038082E2AtanPositive : QI := ⟨((3178611332872788223490038066802598821882914426960648431818691484295074644885146755405299339664819863604833759645471193827667974041245339260170234789395443599667060327186919651 : Rat) / (859165191650390625 * 2 ^ 520)), ((15893056664377351606022797580613464066495526944016199152490320576349256602836405158906374603366372689426742449046057510687519391136123702738454967304267805942333847407830944657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G038082E2AtanValue : QI := ⟨((74070086609 : Rat) / 68719476736), ((592560692873 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f467544ea82ce9c1 : q11EdgeS002G038082E2AtanSeries.lo = N3.frac (4528148434216692433612853388107312374232205843499713776939171384080202765053724631212807697502222219671265785921790160918907414955708566374640439985171864611999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e12e591aa7e93e45 : q11EdgeS002G038082E2AtanSeries.hi = N3.frac (4528148434357311597340281118418906287559319379268705627604558039645708562558685360916517860989848395985934373689712375946775131301697634846962312370973511390049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanSeries_exact : atser q11EdgeS002G038082E2AtanRatio = q11EdgeS002G038082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082E2AtanRatio q11EdgeS002G038082E2AtanDown q11EdgeS002G038082E2AtanUp q11EdgeS002G038082E2AtanH0 q11EdgeS002G038082E2AtanP6 q11EdgeS002G038082E2AtanSeries
    q11EdgeS002G038082E2AtanDown_exact q11EdgeS002G038082E2AtanUp_exact q11EdgeS002G038082E2AtanH0_exact q11EdgeS002G038082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E2AtanDown = N3.frac (32210713081) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082E2AtanUp = N3.frac (16105356541) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G038082E2AtanH0 = N3.frac (8944937490750067699655981305727666475883696465619357766558264353637803033311167916766821657801921996199035481619269171850613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb9ff6838d77cd52
  have hBridge7 : q11EdgeS002G038082E2AtanP6 = N3.frac (1247395210170675982159762886674904568134918543125032185432541694956759942540876185717516118458263099357927180594993192713699361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_031a2d8022df625b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32210713081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32210713081 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G038082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (32210713081 : Int) * (8944937490750067699655981305727666475883696465619357766558264353637803033311167916766821657801921996199035481619269171850613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (288122815042030522154944496244293606778352152779758913978097229964377192101177515159988581599754474549909904467376928575388577136968653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanH0) = N3.frac (288122815042030522154944496244293606778352152779758913978097229964377192101177515159988581599754474549909904467376928575388577136968653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32210713081 : Int) * (1247395210170675982159762886674904568134918543125032185432541694956759942540876185717516118458263099357927180594993192713699361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (40179489213421337101165997045677669167250076489906936833857988416821619210578208932492581807651920767027987737036596595649109895264041241 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanP6) = N3.frac (40179489213421337101165997045677669167250076489906936833857988416821619210578208932492581807651920767027987737036596595649109895264041241) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (40179489213421337101165997045677669167250076489906936833857988416821619210578208932492581807651920767027987737036596595649109895264041241 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (40179489213421337101165997045677669167250076489906936833857988416821619210578208932492581807651920767027987737036596595649109895264041241 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanP6) / (13 : Rat)) = N3.frac (40179489213421337101165997045677669167250076489906936833857988416821619210578208932492581807651920767027987737036596595649109895264041241) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((288122815042030522154944496244293606778352152779758913978097229964377192101177515159988581599754474549909904467376928575388577136968653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (40179489213421337101165997045677669167250076489906936833857988416821619210578208932492581807651920767027987737036596595649109895264041241 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4528148434216692433612853388107312374232205843499713776939171384080202765053724631212807697502222219671265785921790160918907414955708566374640439985171864611999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanH0) - ((q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanP6) / (13 : Rat))) = N3.frac (4528148434216692433612853388107312374232205843499713776939171384080202765053724631212807697502222219671265785921790160918907414955708566374640439985171864611999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((288122815042030522154944496244293606778352152779758913978097229964377192101177515159988581599754474549909904467376928575388577136968653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (40179489213421337101165997045677669167250076489906936833857988416821619210578208932492581807651920767027987737036596595649109895264041241 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4528148434216692433891297248356322240343286203026260024268214414155257837312360490941381518631529207573439377848817971834411369973372180782488771559351670412129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanH0) + ((q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanP6) / (13 : Rat))) = N3.frac (4528148434216692433891297248356322240343286203026260024268214414155257837312360490941381518631529207573439377848817971834411369973372180782488771559351670412129) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16105356541 : Int) * 1099511627776 - (32210713081 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G038082E2AtanUp - q11EdgeS002G038082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4528148434216692433891297248356322240343286203026260024268214414155257837312360490941381518631529207573439377848817971834411369973372180782488771559351670412129 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4528148434357311597340281118418906287559319379268705627604558039645708562558685360916517860989848395985934373689712375946775131301697634846962312370973511390049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanH0) + ((q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G038082E2AtanUp - q11EdgeS002G038082E2AtanDown)) = N3.frac (4528148434357311597340281118418906287559319379268705627604558039645708562558685360916517860989848395985934373689712375946775131301697634846962312370973511390049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G038082E2AtanSeries.lo = N3.frac (4528148434216692433612853388107312374232205843499713776939171384080202765053724631212807697502222219671265785921790160918907414955708566374640439985171864611999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f467544ea82ce9c1
  have hBridge52 : q11EdgeS002G038082E2AtanSeries.hi = N3.frac (4528148434357311597340281118418906287559319379268705627604558039645708562558685360916517860989848395985934373689712375946775131301697634846962312370973511390049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e12e591aa7e93e45
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4528148434216692433612853388107312374232205843499713776939171384080202765053724631212807697502222219671265785921790160918907414955708566374640439985171864611999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4528148434216692433612853388107312374232205843499713776939171384080202765053724631212807697502222219671265785921790160918907414955708566374640439985171864611999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanH0) - ((q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanP6) / (13 : Rat))) = q11EdgeS002G038082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4528148434357311597340281118418906287559319379268705627604558039645708562558685360916517860989848395985934373689712375946775131301697634846962312370973511390049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4528148434357311597340281118418906287559319379268705627604558039645708562558685360916517860989848395985934373689712375946775131301697634846962312370973511390049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanH0) + ((q11EdgeS002G038082E2AtanDown * q11EdgeS002G038082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G038082E2AtanUp - q11EdgeS002G038082E2AtanDown)) = q11EdgeS002G038082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e80b72233a6e6f74 : q11EdgeS002G038082E2AtanShifted.lo = N3.frac (7268316314083145324023895987218275245701277934862527007303261070805365478069433923540176517763038944722292827606205760102140669666871364367953900334901841966194664086946788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6a548847832ef1b : q11EdgeS002G038082E2AtanShifted.hi = N3.frac (1453663262819311162504555658770480869502972135825736879758864981039448785951793575116421849875157606692501605554099425054377869050701079821250519606327545229029923619242282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanShifted_exact : atanS q11EdgeS002G038082E2AtanReduced = q11EdgeS002G038082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082E2AtanReduced q11EdgeS002G038082E2AtanRatio q11EdgeS002G038082E2AtanIndex q11EdgeS002G038082E2AtanSeries q11EdgeS002G038082E2AtanShifted
    q11EdgeS002G038082E2AtanIndex_exact q11EdgeS002G038082E2AtanRatio_exact q11EdgeS002G038082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G038082E2AtanSeries.lo = N3.frac (4528148434216692433612853388107312374232205843499713776939171384080202765053724631212807697502222219671265785921790160918907414955708566374640439985171864611999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f467544ea82ce9c1
  have hBridge9 : q11EdgeS002G038082E2AtanSeries.hi = N3.frac (4528148434357311597340281118418906287559319379268705627604558039645708562558685360916517860989848395985934373689712375946775131301697634846962312370973511390049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e12e591aa7e93e45
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4528148434216692433612853388107312374232205843499713776939171384080202765053724631212807697502222219671265785921790160918907414955708566374640439985171864611999 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7268316314083145324023895987218275245701277934862527007303261070805365478069433923540176517763038944722292827606205760102140669666871364367953900334901841966194664086946788463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G038082E2AtanSeries.lo) = N3.frac (7268316314083145324023895987218275245701277934862527007303261070805365478069433923540176517763038944722292827606205760102140669666871364367953900334901841966194664086946788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4528148434357311597340281118418906287559319379268705627604558039645708562558685360916517860989848395985934373689712375946775131301697634846962312370973511390049 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1453663262819311162504555658770480869502972135825736879758864981039448785951793575116421849875157606692501605554099425054377869050701079821250519606327545229029923619242282781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G038082E2AtanSeries.hi) = N3.frac (1453663262819311162504555658770480869502972135825736879758864981039448785951793575116421849875157606692501605554099425054377869050701079821250519606327545229029923619242282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G038082E2AtanShifted.lo = N3.frac (7268316314083145324023895987218275245701277934862527007303261070805365478069433923540176517763038944722292827606205760102140669666871364367953900334901841966194664086946788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e80b72233a6e6f74
  have hBridge21 : q11EdgeS002G038082E2AtanShifted.hi = N3.frac (1453663262819311162504555658770480869502972135825736879758864981039448785951793575116421849875157606692501605554099425054377869050701079821250519606327545229029923619242282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6a548847832ef1b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7268316314083145324023895987218275245701277934862527007303261070805365478069433923540176517763038944722292827606205760102140669666871364367953900334901841966194664086946788463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7268316314083145324023895987218275245701277934862527007303261070805365478069433923540176517763038944722292827606205760102140669666871364367953900334901841966194664086946788463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G038082E2AtanSeries.lo) = q11EdgeS002G038082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1453663262819311162504555658770480869502972135825736879758864981039448785951793575116421849875157606692501605554099425054377869050701079821250519606327545229029923619242282781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1453663262819311162504555658770480869502972135825736879758864981039448785951793575116421849875157606692501605554099425054377869050701079821250519606327545229029923619242282781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G038082E2AtanSeries.hi) = q11EdgeS002G038082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G038082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1173ccc38ff21439 : q11EdgeS002G038082E2AtanPositive.lo = N3.frac (3178611332872788223490038066802598821882914426960648431818691484295074644885146755405299339664819863604833759645471193827667974041245339260170234789395443599667060327186919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e87468bbb48becc : q11EdgeS002G038082E2AtanPositive.hi = N3.frac (15893056664377351606022797580613464066495526944016199152490320576349256602836405158906374603366372689426742449046057510687519391136123702738454967304267805942333847407830944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082E2AtanPositive_exact : atanP q11EdgeS002G038082E2AtanMagnitude = q11EdgeS002G038082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082E2AtanMagnitude q11EdgeS002G038082E2AtanReduced q11EdgeS002G038082E2AtanShifted q11EdgeS002G038082E2AtanPositive
    q11EdgeS002G038082E2AtanReduced_exact q11EdgeS002G038082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E2AtanMagnitude = N3.frac (485674471237614375809) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (1 : Int) * 260886698525000000000 < (485674471237614375809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224787772712614375808 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082E2AtanShifted.lo = N3.frac (7268316314083145324023895987218275245701277934862527007303261070805365478069433923540176517763038944722292827606205760102140669666871364367953900334901841966194664086946788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e80b72233a6e6f74
  have hBridge24 : q11EdgeS002G038082E2AtanShifted.hi = N3.frac (1453663262819311162504555658770480869502972135825736879758864981039448785951793575116421849875157606692501605554099425054377869050701079821250519606327545229029923619242282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6a548847832ef1b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1453663262819311162504555658770480869502972135825736879758864981039448785951793575116421849875157606692501605554099425054377869050701079821250519606327545229029923619242282781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3178611332872788223490038066802598821882914426960648431818691484295074644885146755405299339664819863604833759645471193827667974041245339260170234789395443599667060327186919651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082E2AtanShifted.hi) = N3.frac (3178611332872788223490038066802598821882914426960648431818691484295074644885146755405299339664819863604833759645471193827667974041245339260170234789395443599667060327186919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7268316314083145324023895987218275245701277934862527007303261070805365478069433923540176517763038944722292827606205760102140669666871364367953900334901841966194664086946788463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15893056664377351606022797580613464066495526944016199152490320576349256602836405158906374603366372689426742449046057510687519391136123702738454967304267805942333847407830944657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082E2AtanShifted.lo) = N3.frac (15893056664377351606022797580613464066495526944016199152490320576349256602836405158906374603366372689426742449046057510687519391136123702738454967304267805942333847407830944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082E2AtanPositive.lo = N3.frac (3178611332872788223490038066802598821882914426960648431818691484295074644885146755405299339664819863604833759645471193827667974041245339260170234789395443599667060327186919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1173ccc38ff21439
  have hBridge46 : q11EdgeS002G038082E2AtanPositive.hi = N3.frac (15893056664377351606022797580613464066495526944016199152490320576349256602836405158906374603366372689426742449046057510687519391136123702738454967304267805942333847407830944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e87468bbb48becc
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3178611332872788223490038066802598821882914426960648431818691484295074644885146755405299339664819863604833759645471193827667974041245339260170234789395443599667060327186919651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3178611332872788223490038066802598821882914426960648431818691484295074644885146755405299339664819863604833759645471193827667974041245339260170234789395443599667060327186919651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082E2AtanShifted.hi) = q11EdgeS002G038082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15893056664377351606022797580613464066495526944016199152490320576349256602836405158906374603366372689426742449046057510687519391136123702738454967304267805942333847407830944657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15893056664377351606022797580613464066495526944016199152490320576349256602836405158906374603366372689426742449046057510687519391136123702738454967304267805942333847407830944657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082E2AtanShifted.lo) = q11EdgeS002G038082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082E2AtanValue_exact : atanI q11EdgeS002G038082E2AtanArgument = q11EdgeS002G038082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082E2AtanArgument q11EdgeS002G038082E2AtanMagnitude q11EdgeS002G038082E2AtanPositive q11EdgeS002G038082E2AtanValue
    q11EdgeS002G038082E2AtanMagnitude_exact q11EdgeS002G038082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E2AtanArgument = N3.frac (485674471237614375809) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (0 : Int) * 260886698525000000000 ≤ (485674471237614375809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485674471237614375809 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082E2AtanPositive.lo = N3.frac (3178611332872788223490038066802598821882914426960648431818691484295074644885146755405299339664819863604833759645471193827667974041245339260170234789395443599667060327186919651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1173ccc38ff21439
  have hBridge10 : q11EdgeS002G038082E2AtanPositive.hi = N3.frac (15893056664377351606022797580613464066495526944016199152490320576349256602836405158906374603366372689426742449046057510687519391136123702738454967304267805942333847407830944657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e87468bbb48becc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1185121385744 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3178611332872788223490038066802598821882914426960648431818691484295074644885146755405299339664819863604833759645471193827667974041245339260170234789395443599667060327186919651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2077033484850104990893184376845769286127186717848621783140771165323789939853575299266735443307459440663477996620840121070913302288108164267142317358330622394081172486331826176 rfl
  have hInt13 : (3178611332872788223490038066802598821882914426960648431818691484295074644885146755405299339664819863604833759645471193827667974041245339260170234789395443599667060327186919651 : Int) * 1099511627776 < ((1185121385744 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 871964113803529219801698221026214790104786101431575285704726028194016997327396007227602582868947614513755817109678746901290524134079986334601353146938216005918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS002G038082E2AtanPositive.lo) = N3.frac (1185121385744) 1099511627776 := root129_rdn_cert (1185121385744 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1185121385746 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15893056664377351606022797580613464066495526944016199152490320576349256602836405158906374603366372689426742449046057510687519391136123702738454967304267805942333847407830944657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10385167550721194375007673731534405735509934732910014559178671245737381913126886237028739768078424934828787925910478080368466111568897879553903541615231111805000089241839992831 rfl
  have hInt17 : (15893056664377351606022797580613464066495526944016199152490320576349256602836405158906374603366372689426742449046057510687519391136123702738454967304267805942333847407830944657 : Int) * 1099511627776 ≤ (1185121385746 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4359820442546976678466739257825514645649929363490970785048814721851652772777970295442950362803610341057381142742116259492553020542042873454814810911113080194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS002G038082E2AtanPositive.hi) = N3.frac (1185121385746) 1099511627776 := root129_rup_cert (1185121385746 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082E2AtanValue.lo = N3.frac (74070086609) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G038082E2AtanValue.hi = N3.frac (592560692873) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1185121385744 : Int) * 68719476736 = (74070086609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082E2AtanPositive.lo) = q11EdgeS002G038082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1185121385746 : Int) * 549755813888 = (592560692873 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082E2AtanPositive.hi) = q11EdgeS002G038082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082E2 : EV := ⟨⟨((-528710542709 : Rat) / 1099511627776), ((-33044408919 : Rat) / 68719476736)⟩, ⟨((-56822455661 : Rat) / 68719476736), ((-1818318581131 : Rat) / 2199023255552)⟩, ⟨((74070086609 : Rat) / 68719476736), ((592560692873 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G038082E2AtU_exact : edge q11EdgeS002G038082E2U q11EdgeS002G038082Y = q11EdgeS002G038082E2 := by
  refine q11Edge082_exact q11EdgeS002G038082E2U q11EdgeS002G038082Y q11EdgeS002G038082E2LogArgument q11EdgeS002G038082E2AtanArgument q11EdgeS002G038082E2LogValue q11EdgeS002G038082E2AtanValue q11EdgeS002G038082E2
    q11EdgeS002G038082E2LogArgument_exact q11EdgeS002G038082E2AtanArgument_exact q11EdgeS002G038082E2LogValue_exact q11EdgeS002G038082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082E2U = N3.frac (485674471237614375809) (1260383001005667205000) := rfl
  have hBridge5 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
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
  have hInt17 : 0 < (1260383001005667205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260383001005667204999 rfl
  have hInt18 : (0 : Int) * 1260383001005667205000 ≤ (485674471237614375809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485674471237614375809 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082E2LogValue.lo = N3.frac (-56822455661) (34359738368) := rfl
  have hBridge25 : q11EdgeS002G038082E2LogValue.hi = N3.frac (-1818318581131) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-56822455661 : Int) * (68719476736 : Int) = (-56822455661 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.lo) = N3.frac (-56822455661) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1818318581131 : Int) * (2199023255552 : Int) = (-1818318581131 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.hi) = N3.frac (-1818318581131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082E2AtanValue.lo = N3.frac (74070086609) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G038082E2AtanValue.hi = N3.frac (592560692873) (549755813888) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-56822455661 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-125541932397 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.lo) - (1 : Rat)) = N3.frac (-125541932397) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86612860316058812098155642880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (485674471237614375809 : Int) * (-125541932397 : Int) * (86612860316058812098155642880000 : Int) = (-60972511635061304891368830184173 : Int) * 1260383001005667205000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS002G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.lo) - (1 : Rat))) = N3.frac (-60972511635061304891368830184173) (86612860316058812098155642880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270665188487683787806736384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (74070086609 : Int) * (270665188487683787806736384 : Int) = (60387188609008820474140625 : Int) * 252076600201133441 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082E2AtanValue.lo) = N3.frac (60387188609008820474140625) (270665188487683787806736384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86612860316058812098155642880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270665188487683787806736384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86612860316058812098155642880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-60972511635061304891368830184173 : Int) * 270665188487683787806736384 + (60387188609008820474140625 : Int) * 86612860316058812098155642880000) * (86612860316058812098155642880000 : Int) = (-41648611280178482339643830184173 : Int) * 86612860316058812098155642880000 * 270665188487683787806736384 := rfl
  have hBridge57 : ((q11EdgeS002G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082E2AtanValue.lo)) = N3.frac (-41648611280178482339643830184173) (86612860316058812098155642880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1818318581131 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4017341836683 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4017341836683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (485674471237614375809 : Int) * (-4017341836683 : Int) * (2771611530113881987140980572160000 : Int) = (-1951120372311762592627812664001547 : Int) * 1260383001005667205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1951120372311762592627812664001547) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (592560692873 : Int) * (2165321507901470302453891072 : Int) = (483097508872885834726015625 : Int) * 252076600201133441 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082E2AtanValue.hi) = N3.frac (483097508872885834726015625) (2165321507901470302453891072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1951120372311762592627812664001547 : Int) * 2165321507901470302453891072 + (483097508872885834726015625 : Int) * 2771611530113881987140980572160000) * (2771611530113881987140980572160000 : Int) = (-1332755560954468724178512664001547 : Int) * 2771611530113881987140980572160000 * 2165321507901470302453891072 := rfl
  have hBridge77 : ((q11EdgeS002G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082E2AtanValue.hi)) = N3.frac (-1332755560954468724178512664001547) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86612860316058812098155642880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-528710542709 : Int) * 86612860316058812098155642880000 ≤ (-41648611280178482339643830184173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3345491306668303160214659530752 rfl
  have hInt80 : (-41648611280178482339643830184173 : Int) * 1099511627776 < ((-528710542709 : Int)+1) * 86612860316058812098155642880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83267369009390508937940983349247 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082E2AtanValue.lo))) = N3.frac (-528710542709) 1099511627776 := root129_rdn_cert (-528710542709 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2771611530113881987140980572160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-528710542704 : Int)-1) * 2771611530113881987140980572160000 < (-1332755560954468724178512664001547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1382100732833242053603914340630527 rfl
  have hInt84 : (-1332755560954468724178512664001547 : Int) * 1099511627776 ≤ (-528710542704 : Int) * 2771611530113881987140980572160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1389510797280639933537066231529472 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082E2AtanValue.hi))) = N3.frac (-528710542704) 1099511627776 := root129_rup_cert (-528710542704 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082E2.g.lo = N3.frac (-528710542709) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-528710542709 : Int) * 1099511627776 = (-528710542709 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082E2AtanValue.lo))) = q11EdgeS002G038082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082E2.g.hi = N3.frac (-33044408919) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-528710542704 : Int) * 68719476736 = (-33044408919 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082E2AtanValue.hi))) = q11EdgeS002G038082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082E2.l.lo = N3.frac (-56822455661) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-56822455661 : Int) * 68719476736 = (-56822455661 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.lo) = q11EdgeS002G038082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082E2.l.hi = N3.frac (-1818318581131) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1818318581131 : Int) * 2199023255552 = (-1818318581131 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082E2LogValue.hi) = q11EdgeS002G038082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082E2.a.lo = N3.frac (74070086609) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (74070086609 : Int) * 68719476736 = (74070086609 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G038082E2AtanValue.lo = q11EdgeS002G038082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082E2.a.hi = N3.frac (592560692873) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (592560692873 : Int) * 549755813888 = (592560692873 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G038082E2AtanValue.hi = q11EdgeS002G038082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082E2_exact : edge (q11EdgeS002G038082X - 2) q11EdgeS002G038082Y = q11EdgeS002G038082E2 := by
  rw [q11EdgeS002G038082E2U_exact]
  exact q11EdgeS002G038082E2AtU_exact

end Li2Lean.P0.Q11Data
end
