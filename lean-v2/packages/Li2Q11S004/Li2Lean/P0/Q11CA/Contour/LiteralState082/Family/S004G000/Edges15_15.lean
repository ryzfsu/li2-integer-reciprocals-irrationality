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
def q11EdgeS004G000082E2U : Rat := ((53590141748442683081 : Rat) / 212877805902500845000)
def q11EdgeS004G000082E2LogArgument : Rat := ((16378403679279115646524658699486203652561 : Rat) / 45316960245862823602998225225714025000000)
def q11EdgeS004G000082E2AtanArgument : Rat := ((53590141748442683081 : Rat) / 116217470230000000000)
theorem q11EdgeS004G000082E2U_exact : q11EdgeS004G000082X - 2 = q11EdgeS004G000082E2U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 1 - (2 : Int) * 212877805902500845000) * (212877805902500845000 : Int) = (53590141748442683081 : Int) * 212877805902500845000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082X - (2 : Rat)) = N3.frac (53590141748442683081) (212877805902500845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082E2U = N3.frac (53590141748442683081) (212877805902500845000) := rfl
  have hInt9 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53590141748442683081 : Int) * 212877805902500845000 = (53590141748442683081 : Int) * 212877805902500845000 := rfl
  have hBridge12 : (q11EdgeS004G000082X - (2 : Rat)) = q11EdgeS004G000082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082E2LogArgument_exact : q11EdgeS004G000082E2U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082E2LogArgument := by
  have hBridge1 : q11EdgeS004G000082E2U = N3.frac (53590141748442683081) (212877805902500845000) := rfl
  have hInt2 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53590141748442683081 : Int) * (53590141748442683081 : Int) * (45316960245862823602998225225714025000000 : Int) = (2871903292618179393624658699486203652561 : Int) * 212877805902500845000 * 212877805902500845000 := rfl
  have hBridge6 : (q11EdgeS004G000082E2U * q11EdgeS004G000082E2U) = N3.frac (2871903292618179393624658699486203652561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2U ^ 2) = (q11EdgeS004G000082E2U * q11EdgeS004G000082E2U) := pow_two q11EdgeS004G000082E2U
  have hBridge8 : (q11EdgeS004G000082E2U ^ 2) = N3.frac (2871903292618179393624658699486203652561) (45316960245862823602998225225714025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt10 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23243494046000000 : Int) * (23243494046000000 : Int) * (1812678409834512944119929009028561 : Int) = (540260015466437450116000000000000 : Int) * 42575561180500169 * 42575561180500169 := rfl
  have hBridge14 : (q11EdgeS004G000082Y * q11EdgeS004G000082Y) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G000082Y ^ 2) = (q11EdgeS004G000082Y * q11EdgeS004G000082Y) := pow_two q11EdgeS004G000082Y
  have hBridge16 : (q11EdgeS004G000082Y ^ 2) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := hBridge15.trans hBridge14
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2871903292618179393624658699486203652561 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 45316960245862823602998225225714025000000) * (45316960245862823602998225225714025000000 : Int) = (16378403679279115646524658699486203652561 : Int) * 45316960245862823602998225225714025000000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082E2U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (16378403679279115646524658699486203652561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082E2LogArgument = N3.frac (16378403679279115646524658699486203652561) (45316960245862823602998225225714025000000) := rfl
  have hInt23 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16378403679279115646524658699486203652561 : Int) * 45316960245862823602998225225714025000000 = (16378403679279115646524658699486203652561 : Int) * 45316960245862823602998225225714025000000 := rfl
  have hBridge26 : ((q11EdgeS004G000082E2U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082E2AtanArgument_exact : q11EdgeS004G000082E2U / q11EdgeS004G000082Y = q11EdgeS004G000082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G000082E2U = N3.frac (53590141748442683081) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53590141748442683081 : Int) * 42575561180500169 * (116217470230000000000 : Int) = (53590141748442683081 : Int) * 212877805902500845000 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082E2U / q11EdgeS004G000082Y) = N3.frac (53590141748442683081) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082E2AtanArgument = N3.frac (53590141748442683081) (116217470230000000000) := rfl
  have hInt10 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53590141748442683081 : Int) * 116217470230000000000 = (53590141748442683081 : Int) * 116217470230000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082E2U / q11EdgeS004G000082Y) = q11EdgeS004G000082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082E2LogK : Int := -1
def q11EdgeS004G000082E2LogDown : Rat := ((794768457199 : Rat) / 1099511627776)
def q11EdgeS004G000082E2LogUp : Rat := ((49673028575 : Rat) / 68719476736)
def q11EdgeS004G000082E2LogY : Rat := ((-304743170577 : Rat) / 1894280084975)
theorem q11EdgeS004G000082E2LogK_exact : logRed q11EdgeS004G000082E2LogArgument = q11EdgeS004G000082E2LogK := by
  have hBridge1 : q11EdgeS004G000082E2LogArgument = N3.frac (16378403679279115646524658699486203652561) (45316960245862823602998225225714025000000) := rfl
  have hInt2 : (45316960245862823602998225225714025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12311599915947193785282774897744885045041 : Int) * 16378403679279115646524658699486203652561 + (-4449644289183560871366208608133873670688 : Int) * 45316960245862823602998225225714025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082E2LogArgument.num = (16378403679279115646524658699486203652561 : Int) ∧ q11EdgeS004G000082E2LogArgument.den = (45316960245862823602998225225714025000000 : Nat) := N3.canonical hInt2 (12311599915947193785282774897744885045041) (-4449644289183560871366208608133873670688) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16378403679279115646524658699486203652561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16378403679279115646524658699486203652561 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16378403679279115646524658699486203652561 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45316960245862823602998225225714025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45316960245862823602998225225714025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45316960245862823602998225225714025000000 = 135 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16378403679279115646524658699486203652561 : Int) * 4 * (11329240061465705900749556306428506250000 : Int) = (16378403679279115646524658699486203652561 : Int) * 45316960245862823602998225225714025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G000082E2LogArgument / pow2z (-2 : Int)) = N3.frac (16378403679279115646524658699486203652561) (11329240061465705900749556306428506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (11329240061465705900749556306428506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11329240061465705900749556306428506249999 rfl
  have hInt42 : (4 : Int) * 11329240061465705900749556306428506250000 < (16378403679279115646524658699486203652561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3818250791974523336575750872744585957682 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G000082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 135 = -2 := rfl
  have he : (Nat.log2 q11EdgeS004G000082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16378403679279115646524658699486203652561 : Int) - (Nat.log2 45316960245862823602998225225714025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS004G000082E2LogArgument (-2) he hBridge43
theorem q11EdgeS004G000082E2LogDown_exact : rdn (q11EdgeS004G000082E2LogArgument / pow2z q11EdgeS004G000082E2LogK) = q11EdgeS004G000082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G000082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G000082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G000082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G000082E2LogArgument = N3.frac (16378403679279115646524658699486203652561) (45316960245862823602998225225714025000000) := rfl
  have hInt11 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22658480122931411801499112612857012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16378403679279115646524658699486203652561 : Int) * 2 * (22658480122931411801499112612857012500000 : Int) = (16378403679279115646524658699486203652561 : Int) * 45316960245862823602998225225714025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082E2LogArgument / pow2z q11EdgeS004G000082E2LogK) = N3.frac (16378403679279115646524658699486203652561) (22658480122931411801499112612857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (22658480122931411801499112612857012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (794768457199 : Int) * 22658480122931411801499112612857012500000 ≤ (16378403679279115646524658699486203652561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201867979687157306985396668723873634336 rfl
  have hInt19 : (16378403679279115646524658699486203652561 : Int) * 1099511627776 < ((794768457199 : Int)+1) * 22658480122931411801499112612857012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22456612143244254494513715944133138865663 rfl
  have hBridge20 : (rdn (q11EdgeS004G000082E2LogArgument / pow2z q11EdgeS004G000082E2LogK)) = N3.frac (794768457199) 1099511627776 := root129_rdn_cert (794768457199 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G000082E2LogDown = N3.frac (794768457199) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (794768457199 : Int) * 1099511627776 = (794768457199 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G000082E2LogArgument / pow2z q11EdgeS004G000082E2LogK)) = q11EdgeS004G000082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G000082E2LogUp_exact : rup (q11EdgeS004G000082E2LogArgument / pow2z q11EdgeS004G000082E2LogK) = q11EdgeS004G000082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G000082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G000082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G000082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G000082E2LogArgument = N3.frac (16378403679279115646524658699486203652561) (45316960245862823602998225225714025000000) := rfl
  have hInt18 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22658480122931411801499112612857012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16378403679279115646524658699486203652561 : Int) * 2 * (22658480122931411801499112612857012500000 : Int) = (16378403679279115646524658699486203652561 : Int) * 45316960245862823602998225225714025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G000082E2LogArgument / pow2z q11EdgeS004G000082E2LogK) = N3.frac (16378403679279115646524658699486203652561) (22658480122931411801499112612857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (22658480122931411801499112612857012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((794768457200 : Int)-1) * 22658480122931411801499112612857012500000 < (16378403679279115646524658699486203652561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201867979687157306985396668723873634335 rfl
  have hInt26 : (16378403679279115646524658699486203652561 : Int) * 1099511627776 ≤ (794768457200 : Int) * 22658480122931411801499112612857012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22456612143244254494513715944133138865664 rfl
  have hBridge27 : (rup (q11EdgeS004G000082E2LogArgument / pow2z q11EdgeS004G000082E2LogK)) = N3.frac (794768457200) 1099511627776 := root129_rup_cert (794768457200 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G000082E2LogUp = N3.frac (49673028575) (68719476736) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (794768457200 : Int) * 68719476736 = (49673028575 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G000082E2LogArgument / pow2z q11EdgeS004G000082E2LogK)) = q11EdgeS004G000082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G000082E2LogY_exact : logCoordinate q11EdgeS004G000082E2LogDown = q11EdgeS004G000082E2LogY := by
  have hBridge1 : q11EdgeS004G000082E2LogDown = N3.frac (794768457199) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794768457199 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304743170577 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082E2LogDown - (1 : Rat)) = N3.frac (-304743170577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794768457199 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894280084975 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082E2LogDown + (1 : Rat)) = N3.frac (1894280084975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304743170577 : Int) * 1099511627776 * (1894280084975 : Int) = (-304743170577 : Int) * 1099511627776 * (1894280084975 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082E2LogDown - (1 : Rat)) / (q11EdgeS004G000082E2LogDown + (1 : Rat))) = N3.frac (-304743170577) (1894280084975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082E2LogDown = ((q11EdgeS004G000082E2LogDown - (1 : Rat)) / (q11EdgeS004G000082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082E2LogDown = N3.frac (-304743170577) (1894280084975) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt23 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304743170577 : Int) * 1894280084975 = (-304743170577 : Int) * 1894280084975 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082E2LogDown = q11EdgeS004G000082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082E2LogH0 : Rat := ((46208514085766362271038106923626932434907997119204203378916435414419938281059078624486121488264460209731164357757045288432668 : Rat) / 45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125)
def q11EdgeS004G000082E2LogH1 : Rat := ((12967661918142386609463089110978506145890075793649407961782269420066746537138329113190087027446568301 : Rat) / 38297068135222906775771750732921554154072991376092392372729307230843869081971016833831334075927734375)
def q11EdgeS004G000082E2LogH2 : Rat := ((724941744467715850618630353432583629150972239786639476851077300081439233248 : Rat) / 3557589919373937344259986511912300950020790510976895009270433552069580078125)
def q11EdgeS004G000082E2LogH3 : Rat := ((144546052166319914100775430707744479687986636183287 : Rat) / 991442425023958686041485254934572774725809717578125)
def q11EdgeS004G000082E2LogH4 : Rat := ((40307083043781728094873236 : Rat) / 355241406992956428854311875)
def q11EdgeS004G000082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082E2LogP1 : Rat := ((92868400013322518512929 : Rat) / 3588297040332893220750625)
def q11EdgeS004G000082E2LogP2 : Rat := ((8624539721034481956709680586727335933540159041 : Rat) / 12875875649661801117421886427721724347088437890625)
def q11EdgeS004G000082E2LogP3 : Rat := ((800947204743819274247470699659864660374446153619305665601405474741089 : Rat) / 46202466485375809665714110544315596753516759882816818302213422754150390625)
def q11EdgeS004G000082E2LogP4 : Rat := ((74382685399701539851602074376243516596690254494016292278165820197718890701400012295574039681 : Rat) / 165788173745553708986024894947712355645337625004728971310516481518804628060480592354248199462890625)
def q11EdgeS004G000082E2LogP5 : Rat := ((6907800981764607186833419482686930495965312660427018018150463149980244957730086370375475324297393770739333357535649 : Rat) / 594897213173365846236096114692244215620532924079787160687029508761161486693545247648203908632231327965561485385894775390625)
def q11EdgeS004G000082E2LogP6 : Rat := ((641516424786937552532908834671018729866431384005971857775963164830929177888308179228563173341397492295358754461264196986924639191584905921 : Rat) / 2134667909332274922194931724935497084048640186753204310086370763653482732561670582501365318316116550611195841416609932817887575578749179840087890625)
theorem q11EdgeS004G000082E2LogH6_exact : hsum (q11EdgeS004G000082E2LogY ^ 2) 6 0 = q11EdgeS004G000082E2LogH6 := by
  have hBridge1 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt2 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge6 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge8 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082E2LogH5_exact : hsum (q11EdgeS004G000082E2LogY ^ 2) 5 1 = q11EdgeS004G000082E2LogH5 := by
  have hBridge1 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt2 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge6 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge8 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92868400013322518512929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3588297040332893220750625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH6)) = q11EdgeS004G000082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082E2LogY ^ 2) 5 0 q11EdgeS004G000082E2LogH6 q11EdgeS004G000082E2LogH5 q11EdgeS004G000082E2LogH6_exact hBridge32
theorem q11EdgeS004G000082E2LogH4_exact : hsum (q11EdgeS004G000082E2LogY ^ 2) 4 2 = q11EdgeS004G000082E2LogH4 := by
  have hBridge1 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt2 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge6 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge8 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E2LogH4 = N3.frac (40307083043781728094873236) (355241406992956428854311875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39471267443661825428256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92868400013322518512929 : Int) * (1 : Int) * (39471267443661825428256875 : Int) = (92868400013322518512929 : Int) * 3588297040332893220750625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH5) = N3.frac (92868400013322518512929) (39471267443661825428256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39471267443661825428256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355241406992956428854311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39471267443661825428256875 + (92868400013322518512929 : Int) * 9) * (355241406992956428854311875 : Int) = (40307083043781728094873236 : Int) * 9 * 39471267443661825428256875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH5)) = N3.frac (40307083043781728094873236) (355241406992956428854311875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355241406992956428854311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355241406992956428854311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40307083043781728094873236 : Int) * 355241406992956428854311875 = (40307083043781728094873236 : Int) * 355241406992956428854311875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH5)) = q11EdgeS004G000082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082E2LogY ^ 2) 4 1 q11EdgeS004G000082E2LogH5 q11EdgeS004G000082E2LogH4 q11EdgeS004G000082E2LogH5_exact hBridge32
theorem q11EdgeS004G000082E2LogH3_exact : hsum (q11EdgeS004G000082E2LogY ^ 2) 3 3 = q11EdgeS004G000082E2LogH3 := by
  have hBridge1 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt2 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge6 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge8 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E2LogH3 = N3.frac (144546052166319914100775430707744479687986636183287) (991442425023958686041485254934572774725809717578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082E2LogH4 = N3.frac (40307083043781728094873236) (355241406992956428854311875) := rfl
  have hInt19 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355241406992956428854311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141634632146279812291640750704938967817972816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92868400013322518512929 : Int) * (40307083043781728094873236 : Int) * (141634632146279812291640750704938967817972816796875 : Int) = (415917145720014544162097143257930267144831340916 : Int) * 3588297040332893220750625 * 355241406992956428854311875 := rfl
  have hBridge23 : ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH4) = N3.frac (415917145720014544162097143257930267144831340916) (141634632146279812291640750704938967817972816796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141634632146279812291640750704938967817972816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (991442425023958686041485254934572774725809717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141634632146279812291640750704938967817972816796875 + (415917145720014544162097143257930267144831340916 : Int) * 7) * (991442425023958686041485254934572774725809717578125 : Int) = (144546052166319914100775430707744479687986636183287 : Int) * 7 * 141634632146279812291640750704938967817972816796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH4)) = N3.frac (144546052166319914100775430707744479687986636183287) (991442425023958686041485254934572774725809717578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (991442425023958686041485254934572774725809717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (991442425023958686041485254934572774725809717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144546052166319914100775430707744479687986636183287 : Int) * 991442425023958686041485254934572774725809717578125 = (144546052166319914100775430707744479687986636183287 : Int) * 991442425023958686041485254934572774725809717578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH4)) = q11EdgeS004G000082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082E2LogY ^ 2) 3 2 q11EdgeS004G000082E2LogH4 q11EdgeS004G000082E2LogH3 q11EdgeS004G000082E2LogH4_exact hBridge32
theorem q11EdgeS004G000082E2LogH2_exact : hsum (q11EdgeS004G000082E2LogY ^ 2) 2 4 = q11EdgeS004G000082E2LogH2 := by
  have hBridge1 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt2 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge6 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge8 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E2LogH2 = N3.frac (724941744467715850618630353432583629150972239786639476851077300081439233248) (3557589919373937344259986511912300950020790510976895009270433552069580078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082E2LogH3 = N3.frac (144546052166319914100775430707744479687986636183287) (991442425023958686041485254934572774725809717578125) := rfl
  have hInt19 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (991442425023958686041485254934572774725809717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3557589919373937344259986511912300950020790510976895009270433552069580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92868400013322518512929 : Int) * (144546052166319914100775430707744479687986636183287 : Int) * (3557589919373937344259986511912300950020790510976895009270433552069580078125 : Int) = (13423760592928381766633051050123439146814137591260474996990589667523217623 : Int) * 3588297040332893220750625 * 991442425023958686041485254934572774725809717578125 := rfl
  have hBridge23 : ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH3) = N3.frac (13423760592928381766633051050123439146814137591260474996990589667523217623) (3557589919373937344259986511912300950020790510976895009270433552069580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3557589919373937344259986511912300950020790510976895009270433552069580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3557589919373937344259986511912300950020790510976895009270433552069580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3557589919373937344259986511912300950020790510976895009270433552069580078125 + (13423760592928381766633051050123439146814137591260474996990589667523217623 : Int) * 5) * (3557589919373937344259986511912300950020790510976895009270433552069580078125 : Int) = (724941744467715850618630353432583629150972239786639476851077300081439233248 : Int) * 5 * 3557589919373937344259986511912300950020790510976895009270433552069580078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH3)) = N3.frac (724941744467715850618630353432583629150972239786639476851077300081439233248) (3557589919373937344259986511912300950020790510976895009270433552069580078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3557589919373937344259986511912300950020790510976895009270433552069580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3557589919373937344259986511912300950020790510976895009270433552069580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (724941744467715850618630353432583629150972239786639476851077300081439233248 : Int) * 3557589919373937344259986511912300950020790510976895009270433552069580078125 = (724941744467715850618630353432583629150972239786639476851077300081439233248 : Int) * 3557589919373937344259986511912300950020790510976895009270433552069580078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH3)) = q11EdgeS004G000082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082E2LogY ^ 2) 2 3 q11EdgeS004G000082E2LogH3 q11EdgeS004G000082E2LogH2 q11EdgeS004G000082E2LogH3_exact hBridge32
theorem q11EdgeS004G000082E2LogH1_exact : hsum (q11EdgeS004G000082E2LogY ^ 2) 1 5 = q11EdgeS004G000082E2LogH1 := by
  have hBridge1 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt2 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge6 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge8 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E2LogH1 = N3.frac (12967661918142386609463089110978506145890075793649407961782269420066746537138329113190087027446568301) (38297068135222906775771750732921554154072991376092392372729307230843869081971016833831334075927734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082E2LogH2 = N3.frac (724941744467715850618630353432583629150972239786639476851077300081439233248) (3557589919373937344259986511912300950020790510976895009270433552069580078125) := rfl
  have hInt19 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3557589919373937344259986511912300950020790510976895009270433552069580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12765689378407635591923916910973851384690997125364130790909769076947956360657005611277111358642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92868400013322518512929 : Int) * (724941744467715850618630353432583629150972239786639476851077300081439233248 : Int) * (12765689378407635591923916910973851384690997125364130790909769076947956360657005611277111358642578125 : Int) = (67324179911583672513057400001551587066359556095092390290833447706263392160441167304325222934663392 : Int) * 3588297040332893220750625 * 3557589919373937344259986511912300950020790510976895009270433552069580078125 := rfl
  have hBridge23 : ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH2) = N3.frac (67324179911583672513057400001551587066359556095092390290833447706263392160441167304325222934663392) (12765689378407635591923916910973851384690997125364130790909769076947956360657005611277111358642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12765689378407635591923916910973851384690997125364130790909769076947956360657005611277111358642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38297068135222906775771750732921554154072991376092392372729307230843869081971016833831334075927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12765689378407635591923916910973851384690997125364130790909769076947956360657005611277111358642578125 + (67324179911583672513057400001551587066359556095092390290833447706263392160441167304325222934663392 : Int) * 3) * (38297068135222906775771750732921554154072991376092392372729307230843869081971016833831334075927734375 : Int) = (12967661918142386609463089110978506145890075793649407961782269420066746537138329113190087027446568301 : Int) * 3 * 12765689378407635591923916910973851384690997125364130790909769076947956360657005611277111358642578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH2)) = N3.frac (12967661918142386609463089110978506145890075793649407961782269420066746537138329113190087027446568301) (38297068135222906775771750732921554154072991376092392372729307230843869081971016833831334075927734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38297068135222906775771750732921554154072991376092392372729307230843869081971016833831334075927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38297068135222906775771750732921554154072991376092392372729307230843869081971016833831334075927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12967661918142386609463089110978506145890075793649407961782269420066746537138329113190087027446568301 : Int) * 38297068135222906775771750732921554154072991376092392372729307230843869081971016833831334075927734375 = (12967661918142386609463089110978506145890075793649407961782269420066746537138329113190087027446568301 : Int) * 38297068135222906775771750732921554154072991376092392372729307230843869081971016833831334075927734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH2)) = q11EdgeS004G000082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082E2LogY ^ 2) 1 4 q11EdgeS004G000082E2LogH2 q11EdgeS004G000082E2LogH1 q11EdgeS004G000082E2LogH2_exact hBridge32
theorem q11EdgeS004G000082E2LogH0_exact : hsum (q11EdgeS004G000082E2LogY ^ 2) 0 6 = q11EdgeS004G000082E2LogH0 := by
  have hBridge1 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt2 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge6 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge8 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E2LogH0 = N3.frac (46208514085766362271038106923626932434907997119204203378916435414419938281059078624486121488264460209731164357757045288432668) (45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082E2LogH1 = N3.frac (12967661918142386609463089110978506145890075793649407961782269420066746537138329113190087027446568301) (38297068135222906775771750732921554154072991376092392372729307230843869081971016833831334075927734375) := rfl
  have hInt19 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38297068135222906775771750732921554154072991376092392372729307230843869081971016833831334075927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92868400013322518512929 : Int) * (12967661918142386609463089110978506145890075793649407961782269420066746537138329113190087027446568301 : Int) * (45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 : Int) = (401428671417192110858706092324127832126961965060592006015163239810503805656094555574420523582647956382929983043147583354543 : Int) * 3588297040332893220750625 * 38297068135222906775771750732921554154072991376092392372729307230843869081971016833831334075927734375 := rfl
  have hBridge23 : ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH1) = N3.frac (401428671417192110858706092324127832126961965060592006015163239810503805656094555574420523582647956382929983043147583354543) (45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 + (401428671417192110858706092324127832126961965060592006015163239810503805656094555574420523582647956382929983043147583354543 : Int) * 1) * (45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 : Int) = (46208514085766362271038106923626932434907997119204203378916435414419938281059078624486121488264460209731164357757045288432668 : Int) * 1 * 45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH1)) = N3.frac (46208514085766362271038106923626932434907997119204203378916435414419938281059078624486121488264460209731164357757045288432668) (45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46208514085766362271038106923626932434907997119204203378916435414419938281059078624486121488264460209731164357757045288432668 : Int) * 45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 = (46208514085766362271038106923626932434907997119204203378916435414419938281059078624486121488264460209731164357757045288432668 : Int) * 45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082E2LogY ^ 2) * q11EdgeS004G000082E2LogH1)) = q11EdgeS004G000082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082E2LogY ^ 2) 0 5 q11EdgeS004G000082E2LogH1 q11EdgeS004G000082E2LogH0 q11EdgeS004G000082E2LogH1_exact hBridge32
theorem q11EdgeS004G000082E2LogP0_exact : (q11EdgeS004G000082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082E2LogP0 := by
  have hBridge1 : q11EdgeS004G000082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082E2LogP1_exact : (q11EdgeS004G000082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082E2LogP1 := by
  have hBridge1 : q11EdgeS004G000082E2LogP1 = N3.frac (92868400013322518512929) (3588297040332893220750625) := rfl
  have hBridge2 : q11EdgeS004G000082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt4 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge8 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge10 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92868400013322518512929 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1 * 3588297040332893220750625 := rfl
  have hBridge15 : (q11EdgeS004G000082E2LogP0 * (q11EdgeS004G000082E2LogY ^ 2)) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92868400013322518512929 : Int) * 3588297040332893220750625 = (92868400013322518512929 : Int) * 3588297040332893220750625 := rfl
  have hBridge19 : (q11EdgeS004G000082E2LogP0 * (q11EdgeS004G000082E2LogY ^ 2)) = q11EdgeS004G000082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E2LogY ^ 2) 0 q11EdgeS004G000082E2LogP0 q11EdgeS004G000082E2LogP1 q11EdgeS004G000082E2LogP0_exact hBridge19
theorem q11EdgeS004G000082E2LogP2_exact : (q11EdgeS004G000082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082E2LogP2 := by
  have hBridge1 : q11EdgeS004G000082E2LogP2 = N3.frac (8624539721034481956709680586727335933540159041) (12875875649661801117421886427721724347088437890625) := rfl
  have hBridge2 : q11EdgeS004G000082E2LogP1 = N3.frac (92868400013322518512929) (3588297040332893220750625) := rfl
  have hBridge3 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt4 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge8 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge10 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge9.trans hBridge8
  have hInt11 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12875875649661801117421886427721724347088437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92868400013322518512929 : Int) * (92868400013322518512929 : Int) * (12875875649661801117421886427721724347088437890625 : Int) = (8624539721034481956709680586727335933540159041 : Int) * 3588297040332893220750625 * 3588297040332893220750625 := rfl
  have hBridge15 : (q11EdgeS004G000082E2LogP1 * (q11EdgeS004G000082E2LogY ^ 2)) = N3.frac (8624539721034481956709680586727335933540159041) (12875875649661801117421886427721724347088437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12875875649661801117421886427721724347088437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12875875649661801117421886427721724347088437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8624539721034481956709680586727335933540159041 : Int) * 12875875649661801117421886427721724347088437890625 = (8624539721034481956709680586727335933540159041 : Int) * 12875875649661801117421886427721724347088437890625 := rfl
  have hBridge19 : (q11EdgeS004G000082E2LogP1 * (q11EdgeS004G000082E2LogY ^ 2)) = q11EdgeS004G000082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E2LogY ^ 2) 1 q11EdgeS004G000082E2LogP1 q11EdgeS004G000082E2LogP2 q11EdgeS004G000082E2LogP1_exact hBridge19
theorem q11EdgeS004G000082E2LogP3_exact : (q11EdgeS004G000082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082E2LogP3 := by
  have hBridge1 : q11EdgeS004G000082E2LogP3 = N3.frac (800947204743819274247470699659864660374446153619305665601405474741089) (46202466485375809665714110544315596753516759882816818302213422754150390625) := rfl
  have hBridge2 : q11EdgeS004G000082E2LogP2 = N3.frac (8624539721034481956709680586727335933540159041) (12875875649661801117421886427721724347088437890625) := rfl
  have hBridge3 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt4 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge8 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge10 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge9.trans hBridge8
  have hInt11 : (12875875649661801117421886427721724347088437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46202466485375809665714110544315596753516759882816818302213422754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8624539721034481956709680586727335933540159041 : Int) * (92868400013322518512929 : Int) * (46202466485375809665714110544315596753516759882816818302213422754150390625 : Int) = (800947204743819274247470699659864660374446153619305665601405474741089 : Int) * 12875875649661801117421886427721724347088437890625 * 3588297040332893220750625 := rfl
  have hBridge15 : (q11EdgeS004G000082E2LogP2 * (q11EdgeS004G000082E2LogY ^ 2)) = N3.frac (800947204743819274247470699659864660374446153619305665601405474741089) (46202466485375809665714110544315596753516759882816818302213422754150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46202466485375809665714110544315596753516759882816818302213422754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46202466485375809665714110544315596753516759882816818302213422754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (800947204743819274247470699659864660374446153619305665601405474741089 : Int) * 46202466485375809665714110544315596753516759882816818302213422754150390625 = (800947204743819274247470699659864660374446153619305665601405474741089 : Int) * 46202466485375809665714110544315596753516759882816818302213422754150390625 := rfl
  have hBridge19 : (q11EdgeS004G000082E2LogP2 * (q11EdgeS004G000082E2LogY ^ 2)) = q11EdgeS004G000082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E2LogY ^ 2) 2 q11EdgeS004G000082E2LogP2 q11EdgeS004G000082E2LogP3 q11EdgeS004G000082E2LogP2_exact hBridge19
theorem q11EdgeS004G000082E2LogP4_exact : (q11EdgeS004G000082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082E2LogP4 := by
  have hBridge1 : q11EdgeS004G000082E2LogP4 = N3.frac (74382685399701539851602074376243516596690254494016292278165820197718890701400012295574039681) (165788173745553708986024894947712355645337625004728971310516481518804628060480592354248199462890625) := rfl
  have hBridge2 : q11EdgeS004G000082E2LogP3 = N3.frac (800947204743819274247470699659864660374446153619305665601405474741089) (46202466485375809665714110544315596753516759882816818302213422754150390625) := rfl
  have hBridge3 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt4 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge8 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge10 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge9.trans hBridge8
  have hInt11 : (46202466485375809665714110544315596753516759882816818302213422754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165788173745553708986024894947712355645337625004728971310516481518804628060480592354248199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800947204743819274247470699659864660374446153619305665601405474741089 : Int) * (92868400013322518512929 : Int) * (165788173745553708986024894947712355645337625004728971310516481518804628060480592354248199462890625 : Int) = (74382685399701539851602074376243516596690254494016292278165820197718890701400012295574039681 : Int) * 46202466485375809665714110544315596753516759882816818302213422754150390625 * 3588297040332893220750625 := rfl
  have hBridge15 : (q11EdgeS004G000082E2LogP3 * (q11EdgeS004G000082E2LogY ^ 2)) = N3.frac (74382685399701539851602074376243516596690254494016292278165820197718890701400012295574039681) (165788173745553708986024894947712355645337625004728971310516481518804628060480592354248199462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165788173745553708986024894947712355645337625004728971310516481518804628060480592354248199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165788173745553708986024894947712355645337625004728971310516481518804628060480592354248199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74382685399701539851602074376243516596690254494016292278165820197718890701400012295574039681 : Int) * 165788173745553708986024894947712355645337625004728971310516481518804628060480592354248199462890625 = (74382685399701539851602074376243516596690254494016292278165820197718890701400012295574039681 : Int) * 165788173745553708986024894947712355645337625004728971310516481518804628060480592354248199462890625 := rfl
  have hBridge19 : (q11EdgeS004G000082E2LogP3 * (q11EdgeS004G000082E2LogY ^ 2)) = q11EdgeS004G000082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E2LogY ^ 2) 3 q11EdgeS004G000082E2LogP3 q11EdgeS004G000082E2LogP4 q11EdgeS004G000082E2LogP3_exact hBridge19
theorem q11EdgeS004G000082E2LogP5_exact : (q11EdgeS004G000082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082E2LogP5 := by
  have hBridge1 : q11EdgeS004G000082E2LogP5 = N3.frac (6907800981764607186833419482686930495965312660427018018150463149980244957730086370375475324297393770739333357535649) (594897213173365846236096114692244215620532924079787160687029508761161486693545247648203908632231327965561485385894775390625) := rfl
  have hBridge2 : q11EdgeS004G000082E2LogP4 = N3.frac (74382685399701539851602074376243516596690254494016292278165820197718890701400012295574039681) (165788173745553708986024894947712355645337625004728971310516481518804628060480592354248199462890625) := rfl
  have hBridge3 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt4 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge8 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge10 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge9.trans hBridge8
  have hInt11 : (165788173745553708986024894947712355645337625004728971310516481518804628060480592354248199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594897213173365846236096114692244215620532924079787160687029508761161486693545247648203908632231327965561485385894775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74382685399701539851602074376243516596690254494016292278165820197718890701400012295574039681 : Int) * (92868400013322518512929 : Int) * (594897213173365846236096114692244215620532924079787160687029508761161486693545247648203908632231327965561485385894775390625 : Int) = (6907800981764607186833419482686930495965312660427018018150463149980244957730086370375475324297393770739333357535649 : Int) * 165788173745553708986024894947712355645337625004728971310516481518804628060480592354248199462890625 * 3588297040332893220750625 := rfl
  have hBridge15 : (q11EdgeS004G000082E2LogP4 * (q11EdgeS004G000082E2LogY ^ 2)) = N3.frac (6907800981764607186833419482686930495965312660427018018150463149980244957730086370375475324297393770739333357535649) (594897213173365846236096114692244215620532924079787160687029508761161486693545247648203908632231327965561485385894775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594897213173365846236096114692244215620532924079787160687029508761161486693545247648203908632231327965561485385894775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594897213173365846236096114692244215620532924079787160687029508761161486693545247648203908632231327965561485385894775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6907800981764607186833419482686930495965312660427018018150463149980244957730086370375475324297393770739333357535649 : Int) * 594897213173365846236096114692244215620532924079787160687029508761161486693545247648203908632231327965561485385894775390625 = (6907800981764607186833419482686930495965312660427018018150463149980244957730086370375475324297393770739333357535649 : Int) * 594897213173365846236096114692244215620532924079787160687029508761161486693545247648203908632231327965561485385894775390625 := rfl
  have hBridge19 : (q11EdgeS004G000082E2LogP4 * (q11EdgeS004G000082E2LogY ^ 2)) = q11EdgeS004G000082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E2LogY ^ 2) 4 q11EdgeS004G000082E2LogP4 q11EdgeS004G000082E2LogP5 q11EdgeS004G000082E2LogP4_exact hBridge19
theorem q11EdgeS004G000082E2LogP6_exact : (q11EdgeS004G000082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082E2LogP6 := by
  have hBridge1 : q11EdgeS004G000082E2LogP6 = N3.frac (641516424786937552532908834671018729866431384005971857775963164830929177888308179228563173341397492295358754461264196986924639191584905921) (2134667909332274922194931724935497084048640186753204310086370763653482732561670582501365318316116550611195841416609932817887575578749179840087890625) := rfl
  have hBridge2 : q11EdgeS004G000082E2LogP5 = N3.frac (6907800981764607186833419482686930495965312660427018018150463149980244957730086370375475324297393770739333357535649) (594897213173365846236096114692244215620532924079787160687029508761161486693545247648203908632231327965561485385894775390625) := rfl
  have hBridge3 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hInt4 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge8 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge10 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge9.trans hBridge8
  have hInt11 : (594897213173365846236096114692244215620532924079787160687029508761161486693545247648203908632231327965561485385894775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2134667909332274922194931724935497084048640186753204310086370763653482732561670582501365318316116550611195841416609932817887575578749179840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6907800981764607186833419482686930495965312660427018018150463149980244957730086370375475324297393770739333357535649 : Int) * (92868400013322518512929 : Int) * (2134667909332274922194931724935497084048640186753204310086370763653482732561670582501365318316116550611195841416609932817887575578749179840087890625 : Int) = (641516424786937552532908834671018729866431384005971857775963164830929177888308179228563173341397492295358754461264196986924639191584905921 : Int) * 594897213173365846236096114692244215620532924079787160687029508761161486693545247648203908632231327965561485385894775390625 * 3588297040332893220750625 := rfl
  have hBridge15 : (q11EdgeS004G000082E2LogP5 * (q11EdgeS004G000082E2LogY ^ 2)) = N3.frac (641516424786937552532908834671018729866431384005971857775963164830929177888308179228563173341397492295358754461264196986924639191584905921) (2134667909332274922194931724935497084048640186753204310086370763653482732561670582501365318316116550611195841416609932817887575578749179840087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2134667909332274922194931724935497084048640186753204310086370763653482732561670582501365318316116550611195841416609932817887575578749179840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2134667909332274922194931724935497084048640186753204310086370763653482732561670582501365318316116550611195841416609932817887575578749179840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (641516424786937552532908834671018729866431384005971857775963164830929177888308179228563173341397492295358754461264196986924639191584905921 : Int) * 2134667909332274922194931724935497084048640186753204310086370763653482732561670582501365318316116550611195841416609932817887575578749179840087890625 = (641516424786937552532908834671018729866431384005971857775963164830929177888308179228563173341397492295358754461264196986924639191584905921 : Int) * 2134667909332274922194931724935497084048640186753204310086370763653482732561670582501365318316116550611195841416609932817887575578749179840087890625 := rfl
  have hBridge19 : (q11EdgeS004G000082E2LogP5 * (q11EdgeS004G000082E2LogY ^ 2)) = q11EdgeS004G000082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E2LogY ^ 2) 5 q11EdgeS004G000082E2LogP5 q11EdgeS004G000082E2LogP6 q11EdgeS004G000082E2LogP5_exact hBridge19
def q11EdgeS004G000082E2LogPositive : QI := ⟨((-1118992491867 : Rat) / 1099511627776), ((-559496245823 : Rat) / 549755813888)⟩
theorem q11EdgeS004G000082E2LogPositive_exact : logPos q11EdgeS004G000082E2LogArgument q11EdgeS004G000082E2LogK = q11EdgeS004G000082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082E2LogArgument q11EdgeS004G000082E2LogK q11EdgeS004G000082E2LogDown q11EdgeS004G000082E2LogUp q11EdgeS004G000082E2LogY q11EdgeS004G000082E2LogH0 q11EdgeS004G000082E2LogP6 q11EdgeS004G000082E2LogPositive
    q11EdgeS004G000082E2LogDown_exact q11EdgeS004G000082E2LogUp_exact q11EdgeS004G000082E2LogY_exact q11EdgeS004G000082E2LogH0_exact q11EdgeS004G000082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082E2LogDown = N3.frac (794768457199) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082E2LogUp = N3.frac (49673028575) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G000082E2LogY = N3.frac (-304743170577) (1894280084975) := rfl
  have hBridge7 : q11EdgeS004G000082E2LogH0 = N3.frac (46208514085766362271038106923626932434907997119204203378916435414419938281059078624486121488264460209731164357757045288432668) (45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125) := rfl
  have hBridge8 : q11EdgeS004G000082E2LogP6 = N3.frac (641516424786937552532908834671018729866431384005971857775963164830929177888308179228563173341397492295358754461264196986924639191584905921) (2134667909332274922194931724935497084048640186753204310086370763653482732561670582501365318316116550611195841416609932817887575578749179840087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794768457199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794768457198 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894280084975 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894280084974 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304743170577 : Int) * 1 < (0 : Int) * 1894280084975 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304743170576 rfl
  have hBridge16 : q11EdgeS004G000082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G000082E2LogY) = N3.frac (304743170577) (1894280084975) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304743170577) (1894280084975))
  have hInt18 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304743170577 : Int) * (46208514085766362271038106923626932434907997119204203378916435414419938281059078624486121488264460209731164357757045288432668 : Int) * (86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875 : Int) = (-14081729090148405745331742925094006982522421715399071152796531042925378937094598965476228649667321501380933415188777905456350709303209436 : Int) * 1894280084975 * 45807085414349170160179400831302804602781035154143611372901272174609434475402984068911700964681812253348234374713897705078125 := rfl
  have hBridge22 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogH0) = N3.frac (-14081729090148405745331742925094006982522421715399071152796531042925378937094598965476228649667321501380933415188777905456350709303209436) (86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14081729090148405745331742925094006982522421715399071152796531042925378937094598965476228649667321501380933415188777905456350709303209436 : Int) * (86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875 : Int) = (-28163458180296811490663485850188013965044843430798142305593062085850757874189197930952457299334643002761866830377555810912701418606418872 : Int) * 1 * 86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogH0)) = N3.frac (-28163458180296811490663485850188013965044843430798142305593062085850757874189197930952457299334643002761866830377555810912701418606418872) (86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2134667909332274922194931724935497084048640186753204310086370763653482732561670582501365318316116550611195841416609932817887575578749179840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4043658908683347335125476781425136742765522849996059729863946659762874912091616550448644043233371183403779946665022487914697117867309731191693246364593505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304743170577 : Int) * (641516424786937552532908834671018729866431384005971857775963164830929177888308179228563173341397492295358754461264196986924639191584905921 : Int) * (4043658908683347335125476781425136742765522849996059729863946659762874912091616550448644043233371183403779946665022487914697117867309731191693246364593505859375 : Int) = (195497749266792901452983135410140552474047783682398071440881926590540617822623076116594315404197915050124556176199294921449304759805338368061800286417 : Int) * 1894280084975 * 2134667909332274922194931724935497084048640186753204310086370763653482732561670582501365318316116550611195841416609932817887575578749179840087890625 := rfl
  have hBridge32 : ((-q11EdgeS004G000082E2LogY) * q11EdgeS004G000082E2LogP6) = N3.frac (195497749266792901452983135410140552474047783682398071440881926590540617822623076116594315404197915050124556176199294921449304759805338368061800286417) (4043658908683347335125476781425136742765522849996059729863946659762874912091616550448644043233371183403779946665022487914697117867309731191693246364593505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894280084975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304743170577 : Int) * (-304743170577 : Int) * (3588297040332893220750625 : Int) = (92868400013322518512929 : Int) * 1894280084975 * 1894280084975 := rfl
  have hBridge37 : (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) = N3.frac (92868400013322518512929) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G000082E2LogY ^ 2) = (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogY) := pow_two q11EdgeS004G000082E2LogY
  have hBridge39 : (q11EdgeS004G000082E2LogY ^ 2) = N3.frac (92868400013322518512929) (3588297040332893220750625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3588297040332893220750625 - (92868400013322518512929 : Int) * 1) * (3588297040332893220750625 : Int) = (3495428640319570702237696 : Int) * 1 * 3588297040332893220750625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G000082E2LogY ^ 2)) = N3.frac (3495428640319570702237696) (3588297040332893220750625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4043658908683347335125476781425136742765522849996059729863946659762874912091616550448644043233371183403779946665022487914697117867309731191693246364593505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3588297040332893220750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3939005328216608208404904753519454020519803232531866532069251039076939191060416467781349843194436155504017615916192770929696213674502389760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3495428640319570702237696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (195497749266792901452983135410140552474047783682398071440881926590540617822623076116594315404197915050124556176199294921449304759805338368061800286417 : Int) * 3588297040332893220750625 * (3939005328216608208404904753519454020519803232531866532069251039076939191060416467781349843194436155504017615916192770929696213674502389760000000000000000000000 : Int) = (195497749266792901452983135410140552474047783682398071440881926590540617822623076116594315404197915050124556176199294921449304759805338368061800286417 : Int) * 4043658908683347335125476781425136742765522849996059729863946659762874912091616550448644043233371183403779946665022487914697117867309731191693246364593505859375 * (3495428640319570702237696 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G000082E2LogY) * q11EdgeS004G000082E2LogP6) / ((1 : Rat) - (q11EdgeS004G000082E2LogY ^ 2))) = N3.frac (195497749266792901452983135410140552474047783682398071440881926590540617822623076116594315404197915050124556176199294921449304759805338368061800286417) (3939005328216608208404904753519454020519803232531866532069251039076939191060416467781349843194436155504017615916192770929696213674502389760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3939005328216608208404904753519454020519803232531866532069251039076939191060416467781349843194436155504017615916192770929696213674502389760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1969502664108304104202452376759727010259901616265933266034625519538469595530208233890674921597218077752008807958096385464848106837251194880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (195497749266792901452983135410140552474047783682398071440881926590540617822623076116594315404197915050124556176199294921449304759805338368061800286417 : Int) * (1969502664108304104202452376759727010259901616265933266034625519538469595530208233890674921597218077752008807958096385464848106837251194880000000000000000000000 : Int) = (195497749266792901452983135410140552474047783682398071440881926590540617822623076116594315404197915050124556176199294921449304759805338368061800286417 : Int) * 1 * 3939005328216608208404904753519454020519803232531866532069251039076939191060416467781349843194436155504017615916192770929696213674502389760000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G000082E2LogY) * q11EdgeS004G000082E2LogP6) / ((1 : Rat) - (q11EdgeS004G000082E2LogY ^ 2)))) = N3.frac (195497749266792901452983135410140552474047783682398071440881926590540617822623076116594315404197915050124556176199294921449304759805338368061800286417) (1969502664108304104202452376759727010259901616265933266034625519538469595530208233890674921597218077752008807958096385464848106837251194880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G000082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G000082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G000082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G000082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((49673028575 : Int) * 1099511627776 - (794768457199 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G000082E2LogUp - q11EdgeS004G000082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794768457199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794768457199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794768457199 : Int) = (1 : Int) * 1099511627776 * (794768457199 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G000082E2LogUp - q11EdgeS004G000082E2LogDown) / q11EdgeS004G000082E2LogDown) = N3.frac (1) (794768457199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1969502664108304104202452376759727010259901616265933266034625519538469595530208233890674921597218077752008807958096385464848106837251194880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (30330341027267883204717766602099795958002484890495372296933233000892431771165206801916393792597158397380935642554684336158660845293668401152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28163458180296811490663485850188013965044843430798142305593062085850757874189197930952457299334643002761866830377555810912701418606418872 : Int) * 1969502664108304104202452376759727010259901616265933266034625519538469595530208233890674921597218077752008807958096385464848106837251194880000000000000000000000 - (195497749266792901452983135410140552474047783682398071440881926590540617822623076116594315404197915050124556176199294921449304759805338368061800286417 : Int) * 86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875) * (30330341027267883204717766602099795958002484890495372296933233000892431771165206801916393792597158397380935642554684336158660845293668401152000000000000000000000 : Int) = (-9844335836395862808035178383879816377429574808077251760495047426309796314466485381780896685170158856744497862402155727079612762991967310512647080570967672830713 : Int) * 86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875 * 1969502664108304104202452376759727010259901616265933266034625519538469595530208233890674921597218077752008807958096385464848106837251194880000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082E2LogY) * q11EdgeS004G000082E2LogP6) / ((1 : Rat) - (q11EdgeS004G000082E2LogY ^ 2))))) = N3.frac (-9844335836395862808035178383879816377429574808077251760495047426309796314466485381780896685170158856744497862402155727079612762991967310512647080570967672830713) (30330341027267883204717766602099795958002484890495372296933233000892431771165206801916393792597158397380935642554684336158660845293668401152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G000082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30330341027267883204717766602099795958002484890495372296933233000892431771165206801916393792597158397380935642554684336158660845293668401152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30330341027267883204717766602099795958002484890495372296933233000892431771165206801916393792597158397380935642554684336158660845293668401152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9844335836395862808035178383879816377429574808077251760495047426309796314466485381780896685170158856744497862402155727079612762991967310512647080570967672830713 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 30330341027267883204717766602099795958002484890495372296933233000892431771165206801916393792597158397380935642554684336158660845293668401152000000000000000000000) * (30330341027267883204717766602099795958002484890495372296933233000892431771165206801916393792597158397380935642554684336158660845293668401152000000000000000000000 : Int) = (-30867726204868231347221635836263047281669072379135095006385741617264707405163855168885619131373417433464963165449448179662787929079369107184749213890313660480249 : Int) * 30330341027267883204717766602099795958002484890495372296933233000892431771165206801916393792597158397380935642554684336158660845293668401152000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082E2LogY) * q11EdgeS004G000082E2LogP6) / ((1 : Rat) - (q11EdgeS004G000082E2LogY ^ 2))))) + ((q11EdgeS004G000082E2LogK : Rat) * L2.hi)) = N3.frac (-30867726204868231347221635836263047281669072379135095006385741617264707405163855168885619131373417433464963165449448179662787929079369107184749213890313660480249) (30330341027267883204717766602099795958002484890495372296933233000892431771165206801916393792597158397380935642554684336158660845293668401152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1969502664108304104202452376759727010259901616265933266034625519538469595530208233890674921597218077752008807958096385464848106837251194880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28163458180296811490663485850188013965044843430798142305593062085850757874189197930952457299334643002761866830377555810912701418606418872 : Int) * 1969502664108304104202452376759727010259901616265933266034625519538469595530208233890674921597218077752008807958096385464848106837251194880000000000000000000000 + (195497749266792901452983135410140552474047783682398071440881926590540617822623076116594315404197915050124556176199294921449304759805338368061800286417 : Int) * 86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875) * (151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 : Int) = (-49221679151872660653089785095639679033986228959382900115385934129653164877389171764220529703895269711476010394291596984263372397056643619553213294173321120045347 : Int) * 86771449651150429135345369767964862342911880393109622374812798267204762575503059209426628159149252789109489639599258136088848114013671875 * 1969502664108304104202452376759727010259901616265933266034625519538469595530208233890674921597218077752008807958096385464848106837251194880000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082E2LogY) * q11EdgeS004G000082E2LogP6) / ((1 : Rat) - (q11EdgeS004G000082E2LogY ^ 2))))) = N3.frac (-49221679151872660653089785095639679033986228959382900115385934129653164877389171764220529703895269711476010394291596984263372397056643619553213294173321120045347) (151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794768457199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-49221679151872660653089785095639679033986228959382900115385934129653164877389171764220529703895269711476010394291596984263372397056643619553213294173321120045347 : Int) * 794768457199 + (1 : Int) * 151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000) * (151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 : Int) = (-49221679151681848217388945824260389986527189628956046501972420170309686696177068122826747754428420952254199847648621218265123621253577497313213294173321120045347 : Int) * 151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 * 794768457199 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082E2LogY) * q11EdgeS004G000082E2LogP6) / ((1 : Rat) - (q11EdgeS004G000082E2LogY ^ 2))))) + ((q11EdgeS004G000082E2LogUp - q11EdgeS004G000082E2LogDown) / q11EdgeS004G000082E2LogDown)) = N3.frac (-49221679151681848217388945824260389986527189628956046501972420170309686696177068122826747754428420952254199847648621218265123621253577497313213294173321120045347) (151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G000082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-49221679151681848217388945824260389986527189628956046501972420170309686696177068122826747754428420952254199847648621218265123621253577497313213294173321120045347 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000) * (151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 : Int) = (-154338630994043690913169581381040205091701088651234763751635878700631765288179250893345897826588887801846944393922097689194094773477813058992930656543582716287267 : Int) * 151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082E2LogY) * q11EdgeS004G000082E2LogP6) / ((1 : Rat) - (q11EdgeS004G000082E2LogY ^ 2))))) + ((q11EdgeS004G000082E2LogUp - q11EdgeS004G000082E2LogDown) / q11EdgeS004G000082E2LogDown)) + ((q11EdgeS004G000082E2LogK : Rat) * L2.lo)) = N3.frac (-154338630994043690913169581381040205091701088651234763751635878700631765288179250893345897826588887801846944393922097689194094773477813058992930656543582716287267) (151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30330341027267883204717766602099795958002484890495372296933233000892431771165206801916393792597158397380935642554684336158660845293668401152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1118992491867 : Int) * 30330341027267883204717766602099795958002484890495372296933233000892431771165206801916393792597158397380935642554684336158660845293668401152000000000000000000000 ≤ (-30867726204868231347221635836263047281669072379135095006385741617264707405163855168885619131373417433464963165449448179662787929079369107184749213890313660480249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19833318011641067155482028071441309654643941097601957637475238709363532665864881882791660023599555195018660469780535272545411462842828503908837646152420112203776 rfl
  have hInt115 : (-30867726204868231347221635836263047281669072379135095006385741617264707405163855168885619131373417433464963165449448179662787929079369107184749213890313660480249 : Int) * 1099511627776 < ((-1118992491867 : Int)+1) * 30330341027267883204717766602099795958002484890495372296933233000892431771165206801916393792597158397380935642554684336158660845293668401152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10497023015626816049235738530658486303358543792893414659457994291528899105300324919124733768997603202362275172774149063613249382450839897243162353847579887796223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082E2LogY) * q11EdgeS004G000082E2LogP6) / ((1 : Rat) - (q11EdgeS004G000082E2LogY ^ 2))))) + ((q11EdgeS004G000082E2LogK : Rat) * L2.hi))) = N3.frac (-1118992491867) 1099511627776 := root129_rdn_cert (-1118992491867 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1118992491646 : Int)-1) * 151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 < (-154338630994043690913169581381040205091701088651234763751635878700631765288179250893345897826588887801846944393922097689194094773477813058992930656543582716287267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48207424530478877667239501500352351414017528461114089363425959627158557741239036450763491523948298619042557666422909976501759076388924433792981728087473607671807 rfl
  have hInt119 : (-154338630994043690913169581381040205091701088651234763751635878700631765288179250893345897826588887801846944393922097689194094773477813058992930656543582716287267 : Int) * 1099511627776 ≤ (-1118992491646 : Int) * 151651705136339416023588833010498979790012424452476861484666165004462158855826034009581968962985791986904678212773421680793304226468342005760000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103444280605860538356349331510146628375994895991362772121240205377303601114586997558818477439037493367862120546350511704291545150079417571967018271912526392328192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082E2LogY) * q11EdgeS004G000082E2LogP6) / ((1 : Rat) - (q11EdgeS004G000082E2LogY ^ 2))))) + ((q11EdgeS004G000082E2LogUp - q11EdgeS004G000082E2LogDown) / q11EdgeS004G000082E2LogDown)) + ((q11EdgeS004G000082E2LogK : Rat) * L2.lo))) = N3.frac (-1118992491646) 1099511627776 := root129_rup_cert (-1118992491646 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G000082E2LogPositive.lo = N3.frac (-1118992491867) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G000082E2LogPositive.hi = N3.frac (-559496245823) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1118992491867 : Int) * 1099511627776 = (-1118992491867 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082E2LogY) * q11EdgeS004G000082E2LogP6) / ((1 : Rat) - (q11EdgeS004G000082E2LogY ^ 2))))) + ((q11EdgeS004G000082E2LogK : Rat) * L2.hi))) = q11EdgeS004G000082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1118992491646 : Int) * 549755813888 = (-559496245823 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G000082E2LogY * q11EdgeS004G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082E2LogY) * q11EdgeS004G000082E2LogP6) / ((1 : Rat) - (q11EdgeS004G000082E2LogY ^ 2))))) + ((q11EdgeS004G000082E2LogUp - q11EdgeS004G000082E2LogDown) / q11EdgeS004G000082E2LogDown)) + ((q11EdgeS004G000082E2LogK : Rat) * L2.lo))) = q11EdgeS004G000082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G000082E2LogValue : QI := ⟨((-1118992491867 : Rat) / 1099511627776), ((-559496245823 : Rat) / 549755813888)⟩
theorem q11EdgeS004G000082E2LogValue_exact : logI q11EdgeS004G000082E2LogArgument = q11EdgeS004G000082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082E2LogArgument q11EdgeS004G000082E2LogK q11EdgeS004G000082E2LogPositive q11EdgeS004G000082E2LogValue q11EdgeS004G000082E2LogK_exact q11EdgeS004G000082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082E2LogArgument = N3.frac (16378403679279115646524658699486203652561) (45316960245862823602998225225714025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt7 : (0 : Int) * 45316960245862823602998225225714025000000 < (16378403679279115646524658699486203652561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16378403679279115646524658699486203652560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082E2LogPositive.lo = N3.frac (-1118992491867) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G000082E2LogPositive.hi = N3.frac (-559496245823) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G000082E2LogValue.lo = N3.frac (-1118992491867) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G000082E2LogValue.hi = N3.frac (-559496245823) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1118992491867 : Int) * 1099511627776 = (-1118992491867 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G000082E2LogPositive.lo = q11EdgeS004G000082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-559496245823 : Int) * 549755813888 = (-559496245823 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G000082E2LogPositive.hi = q11EdgeS004G000082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082E2AtanMagnitude : Rat := ((53590141748442683081 : Rat) / 116217470230000000000)
def q11EdgeS004G000082E2AtanReduced : Rat := ((53590141748442683081 : Rat) / 116217470230000000000)
def q11EdgeS004G000082E2AtanRatio : Rat := ((-9037186733114633838 : Rat) / 286025082208442683081)
def q11EdgeS004G000082E2AtanDown : Rat := ((-34739931963 : Rat) / 1099511627776)
def q11EdgeS004G000082E2AtanUp : Rat := ((-17369965981 : Rat) / 549755813888)
def q11EdgeS004G000082E2AtanIndex : Nat := 2
theorem q11EdgeS004G000082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082E2AtanArgument = q11EdgeS004G000082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082E2AtanArgument = N3.frac (53590141748442683081) (116217470230000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (0 : Int) * 116217470230000000000 ≤ (53590141748442683081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53590141748442683081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082E2AtanMagnitude = N3.frac (53590141748442683081) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (53590141748442683081 : Int) * 116217470230000000000 = (53590141748442683081 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082E2AtanArgument = q11EdgeS004G000082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082E2AtanMagnitude = q11EdgeS004G000082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G000082E2AtanMagnitude = N3.frac (53590141748442683081) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (53590141748442683081 : Int) * 1 ≤ (1 : Int) * 116217470230000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62627328481557316919 rfl
  have hBridge6 : q11EdgeS004G000082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082E2AtanReduced = N3.frac (53590141748442683081) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (53590141748442683081 : Int) * 116217470230000000000 = (53590141748442683081 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082E2AtanMagnitude = q11EdgeS004G000082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082E2AtanIndex_exact : atIdx q11EdgeS004G000082E2AtanReduced = q11EdgeS004G000082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G000082E2AtanReduced = N3.frac (53590141748442683081) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt12 : (1 : Int) * 116217470230000000000 ≤ (53590141748442683081 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312503663757541464648 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt24 : (3 : Int) * 116217470230000000000 ≤ (53590141748442683081 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80068723297541464648 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (53590141748442683081 : Int) * 8 < (5 : Int) * 116217470230000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152366217162458535351 rfl
  have hBridge37 : q11EdgeS004G000082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G000082E2AtanIndex]
theorem q11EdgeS004G000082E2AtanRatio_exact : (q11EdgeS004G000082E2AtanReduced - (q11EdgeS004G000082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082E2AtanReduced * ((q11EdgeS004G000082E2AtanIndex : Rat) / 4)) = q11EdgeS004G000082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G000082E2AtanReduced = N3.frac (53590141748442683081) (116217470230000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G000082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G000082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G000082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53590141748442683081 : Int) * 2 - (1 : Int) * 116217470230000000000) * (116217470230000000000 : Int) = (-4518593366557316919 : Int) * 116217470230000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G000082E2AtanReduced - ((q11EdgeS004G000082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4518593366557316919) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232434940460000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53590141748442683081 : Int) * (1 : Int) * (232434940460000000000 : Int) = (53590141748442683081 : Int) * 116217470230000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G000082E2AtanReduced * ((q11EdgeS004G000082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (53590141748442683081) (232434940460000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (232434940460000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232434940460000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 232434940460000000000 + (53590141748442683081 : Int) * 1) * (232434940460000000000 : Int) = (286025082208442683081 : Int) * 1 * 232434940460000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082E2AtanReduced * ((q11EdgeS004G000082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (286025082208442683081) (232434940460000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (232434940460000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (286025082208442683081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (286025082208442683081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4518593366557316919 : Int) * 232434940460000000000 * (286025082208442683081 : Int) = (-9037186733114633838 : Int) * 116217470230000000000 * (286025082208442683081 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082E2AtanReduced - ((q11EdgeS004G000082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082E2AtanReduced * ((q11EdgeS004G000082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9037186733114633838) (286025082208442683081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082E2AtanRatio = N3.frac (-9037186733114633838) (286025082208442683081) := rfl
  have hInt35 : (286025082208442683081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (286025082208442683081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-9037186733114633838 : Int) * 286025082208442683081 = (-9037186733114633838 : Int) * 286025082208442683081 := rfl
  have hBridge38 : ((q11EdgeS004G000082E2AtanReduced - ((q11EdgeS004G000082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082E2AtanReduced * ((q11EdgeS004G000082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082E2AtanDown_exact : rdn q11EdgeS004G000082E2AtanRatio = q11EdgeS004G000082E2AtanDown := by
  have hBridge1 : q11EdgeS004G000082E2AtanRatio = N3.frac (-9037186733114633838) (286025082208442683081) := rfl
  have hInt2 : 0 < (286025082208442683081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-34739931963 : Int) * 286025082208442683081 ≤ (-9037186733114633838 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190237860793520933715 rfl
  have hInt4 : (-9037186733114633838 : Int) * 1099511627776 < ((-34739931963 : Int)+1) * 286025082208442683081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95787221414921749365 rfl
  have hBridge5 : (rdn q11EdgeS004G000082E2AtanRatio) = N3.frac (-34739931963) 1099511627776 := root129_rdn_cert (-34739931963 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-34739931963 : Int) * 1099511627776 = (-34739931963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082E2AtanRatio) = q11EdgeS004G000082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082E2AtanUp_exact : rup q11EdgeS004G000082E2AtanRatio = q11EdgeS004G000082E2AtanUp := by
  have hBridge1 : q11EdgeS004G000082E2AtanRatio = N3.frac (-9037186733114633838) (286025082208442683081) := rfl
  have hInt2 : 0 < (286025082208442683081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-34739931962 : Int)-1) * 286025082208442683081 < (-9037186733114633838 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190237860793520933714 rfl
  have hInt4 : (-9037186733114633838 : Int) * 1099511627776 ≤ (-34739931962 : Int) * 286025082208442683081 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95787221414921749366 rfl
  have hBridge5 : (rup q11EdgeS004G000082E2AtanRatio) = N3.frac (-34739931962) 1099511627776 := root129_rup_cert (-34739931962 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082E2AtanUp = N3.frac (-17369965981) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-34739931962 : Int) * 549755813888 = (-17369965981 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082E2AtanRatio) = q11EdgeS004G000082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082E2AtanH0 : Rat := ((90348688894063371623781793775845231659380695993897141815078017084482755823369019669079127422066806005173270309643223273087 : Rat) / (35 * 2 ^ 400))
def q11EdgeS004G000082E2AtanH1 : Rat := ((74714798978398995178294766339583001533635537631314681114378314820511645624086844913544184246998651 : Rat) / (105 * 2 ^ 320))
def q11EdgeS004G000082E2AtanH2 : Rat := ((12359117135174449327939836443392017927786002487000157171739590692731944687 : Rat) / (35 * 2 ^ 240))
def q11EdgeS004G000082E2AtanH3 : Rat := ((1460367780448924996361137753143124557693886362021 : Rat) / (7 * 2 ^ 160))
def q11EdgeS004G000082E2AtanH4 : Rat := ((1207938386355070554587965 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G000082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082E2AtanP1 : Rat := ((1206862872793869033369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G000082E2AtanP2 : Rat := ((1456517993728270507837378393678230435490161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G000082E2AtanP3 : Rat := ((1757817490186863064447134309650266151289889168443402024780182409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G000082E2AtanP4 : Rat := ((2121444666054226246403156229269273187714274064367380163732132894607719441740327805921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G000082E2AtanP5 : Rat := ((2560292804147433621858182394289908349478132763461449325560471120948918891315846879735219011503696904777849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G000082E2AtanP6 : Rat := ((3089922328806842425875257544619201118226182574660188886860562685279939811412456950663979546659365796445656919088276223313043281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G000082E2AtanH6_exact : hsum (-q11EdgeS004G000082E2AtanDown ^ 2) 6 0 = q11EdgeS004G000082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge8 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (-1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082E2AtanH5_exact : hsum (-q11EdgeS004G000082E2AtanDown ^ 2) 5 1 = q11EdgeS004G000082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge8 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (-1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1206862872793869033369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH6)) = q11EdgeS004G000082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082E2AtanDown ^ 2) 5 0 q11EdgeS004G000082E2AtanH6 q11EdgeS004G000082E2AtanH5 q11EdgeS004G000082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_14a755847a72965f : q11EdgeS004G000082E2AtanH4 = N3.frac (1207938386355070554587965) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanH4_exact : hsum (-q11EdgeS004G000082E2AtanDown ^ 2) 4 2 = q11EdgeS004G000082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge8 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (-1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E2AtanH4 = N3.frac (1207938386355070554587965) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14a755847a72965f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1206862872793869033369 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-109714806617624457579 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH5) = N3.frac (-109714806617624457579) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-109714806617624457579 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207938386355070554587965 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH5)) = N3.frac (1207938386355070554587965) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207938386355070554587965 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207938386355070554587965 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH5)) = q11EdgeS004G000082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082E2AtanDown ^ 2) 4 1 q11EdgeS004G000082E2AtanH5 q11EdgeS004G000082E2AtanH4 q11EdgeS004G000082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3fd594dd2ad86f03 : q11EdgeS004G000082E2AtanH3 = N3.frac (1460367780448924996361137753143124557693886362021) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanH3_exact : hsum (-q11EdgeS004G000082E2AtanDown ^ 2) 3 3 = q11EdgeS004G000082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge8 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (-1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E2AtanH3 = N3.frac (1460367780448924996361137753143124557693886362021) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fd594dd2ad86f03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082E2AtanH4 = N3.frac (1207938386355070554587965) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14a755847a72965f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1206862872793869033369 : Int) * (1207938386355070554587965 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-161979554568274548935297081879780280292311565 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH4) = N3.frac (-161979554568274548935297081879780280292311565) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-161979554568274548935297081879780280292311565 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1460367780448924996361137753143124557693886362021 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH4)) = N3.frac (1460367780448924996361137753143124557693886362021) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1460367780448924996361137753143124557693886362021 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1460367780448924996361137753143124557693886362021 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH4)) = q11EdgeS004G000082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082E2AtanDown ^ 2) 3 2 q11EdgeS004G000082E2AtanH4 q11EdgeS004G000082E2AtanH3 q11EdgeS004G000082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_002fc336ea147999 : q11EdgeS004G000082E2AtanH2 = N3.frac (12359117135174449327939836443392017927786002487000157171739590692731944687) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanH2_exact : hsum (-q11EdgeS004G000082E2AtanDown ^ 2) 2 4 = q11EdgeS004G000082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge8 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (-1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E2AtanH2 = N3.frac (12359117135174449327939836443392017927786002487000157171739590692731944687) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_002fc336ea147999
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082E2AtanH3 = N3.frac (1460367780448924996361137753143124557693886362021) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fd594dd2ad86f03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-1206862872793869033369 : Int) * (1460367780448924996361137753143124557693886362021 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-1762463654848195828649212361682336601276958225835107022330543263278749 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH3) = N3.frac (-1762463654848195828649212361682336601276958225835107022330543263278749) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-1762463654848195828649212361682336601276958225835107022330543263278749 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12359117135174449327939836443392017927786002487000157171739590692731944687 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH3)) = N3.frac (12359117135174449327939836443392017927786002487000157171739590692731944687) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12359117135174449327939836443392017927786002487000157171739590692731944687 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12359117135174449327939836443392017927786002487000157171739590692731944687 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH3)) = q11EdgeS004G000082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082E2AtanDown ^ 2) 2 3 q11EdgeS004G000082E2AtanH3 q11EdgeS004G000082E2AtanH2 q11EdgeS004G000082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_095213809ebeaa5f : q11EdgeS004G000082E2AtanH1 = N3.frac (74714798978398995178294766339583001533635537631314681114378314820511645624086844913544184246998651) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanH1_exact : hsum (-q11EdgeS004G000082E2AtanDown ^ 2) 1 5 = q11EdgeS004G000082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge8 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (-1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E2AtanH1 = N3.frac (74714798978398995178294766339583001533635537631314681114378314820511645624086844913544184246998651) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_095213809ebeaa5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082E2AtanH2 = N3.frac (12359117135174449327939836443392017927786002487000157171739590692731944687) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_002fc336ea147999
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1206862872793869033369 : Int) * (12359117135174449327939836443392017927786002487000157171739590692731944687 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-14915759610952568510331125450440825819706883722721944589380484422014926078524779086496265260503 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH2) = N3.frac (-14915759610952568510331125450440825819706883722721944589380484422014926078524779086496265260503) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-14915759610952568510331125450440825819706883722721944589380484422014926078524779086496265260503 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74714798978398995178294766339583001533635537631314681114378314820511645624086844913544184246998651 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH2)) = N3.frac (74714798978398995178294766339583001533635537631314681114378314820511645624086844913544184246998651) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74714798978398995178294766339583001533635537631314681114378314820511645624086844913544184246998651 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74714798978398995178294766339583001533635537631314681114378314820511645624086844913544184246998651 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH2)) = q11EdgeS004G000082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082E2AtanDown ^ 2) 1 4 q11EdgeS004G000082E2AtanH2 q11EdgeS004G000082E2AtanH1 q11EdgeS004G000082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_12cd23a22954e251 : q11EdgeS004G000082E2AtanH0 = N3.frac (90348688894063371623781793775845231659380695993897141815078017084482755823369019669079127422066806005173270309643223273087) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanH0_exact : hsum (-q11EdgeS004G000082E2AtanDown ^ 2) 0 6 = q11EdgeS004G000082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge8 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (-1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E2AtanH0 = N3.frac (90348688894063371623781793775845231659380695993897141815078017084482755823369019669079127422066806005173270309643223273087) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_12cd23a22954e251
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082E2AtanH1 = N3.frac (74714798978398995178294766339583001533635537631314681114378314820511645624086844913544184246998651) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_095213809ebeaa5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1206862872793869033369 : Int) * (74714798978398995178294766339583001533635537631314681114378314820511645624086844913544184246998651 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-30056838978429014175377244260183942159006755125681133995060394439910947220422142958459942738018095083340709402938995073 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH1) = N3.frac (-30056838978429014175377244260183942159006755125681133995060394439910947220422142958459942738018095083340709402938995073) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-30056838978429014175377244260183942159006755125681133995060394439910947220422142958459942738018095083340709402938995073 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90348688894063371623781793775845231659380695993897141815078017084482755823369019669079127422066806005173270309643223273087 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH1)) = N3.frac (90348688894063371623781793775845231659380695993897141815078017084482755823369019669079127422066806005173270309643223273087) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90348688894063371623781793775845231659380695993897141815078017084482755823369019669079127422066806005173270309643223273087 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90348688894063371623781793775845231659380695993897141815078017084482755823369019669079127422066806005173270309643223273087 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082E2AtanDown ^ 2)) * q11EdgeS004G000082E2AtanH1)) = q11EdgeS004G000082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082E2AtanDown ^ 2) 0 5 q11EdgeS004G000082E2AtanH1 q11EdgeS004G000082E2AtanH0 q11EdgeS004G000082E2AtanH1_exact hBridge33
theorem q11EdgeS004G000082E2AtanP0_exact : (q11EdgeS004G000082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G000082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_155d26fe6202550a : q11EdgeS004G000082E2AtanP1 = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanP1_exact : (q11EdgeS004G000082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G000082E2AtanP1 = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_155d26fe6202550a
  have hBridge2 : q11EdgeS004G000082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge10 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1206862872793869033369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E2AtanP0 * (q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1206862872793869033369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1206862872793869033369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082E2AtanP0 * (q11EdgeS004G000082E2AtanDown ^ 2)) = q11EdgeS004G000082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E2AtanDown ^ 2) 0 q11EdgeS004G000082E2AtanP0 q11EdgeS004G000082E2AtanP1 q11EdgeS004G000082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_355f63d343136ffb : q11EdgeS004G000082E2AtanP2 = N3.frac (1456517993728270507837378393678230435490161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanP2_exact : (q11EdgeS004G000082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G000082E2AtanP2 = N3.frac (1456517993728270507837378393678230435490161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_355f63d343136ffb
  have hBridge2 : q11EdgeS004G000082E2AtanP1 = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_155d26fe6202550a
  have hBridge3 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge10 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1206862872793869033369 : Int) * (1206862872793869033369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1456517993728270507837378393678230435490161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E2AtanP1 * (q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (1456517993728270507837378393678230435490161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1456517993728270507837378393678230435490161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1456517993728270507837378393678230435490161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082E2AtanP1 * (q11EdgeS004G000082E2AtanDown ^ 2)) = q11EdgeS004G000082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E2AtanDown ^ 2) 1 q11EdgeS004G000082E2AtanP1 q11EdgeS004G000082E2AtanP2 q11EdgeS004G000082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_29c9b65e33dd6ae8 : q11EdgeS004G000082E2AtanP3 = N3.frac (1757817490186863064447134309650266151289889168443402024780182409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanP3_exact : (q11EdgeS004G000082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G000082E2AtanP3 = N3.frac (1757817490186863064447134309650266151289889168443402024780182409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29c9b65e33dd6ae8
  have hBridge2 : q11EdgeS004G000082E2AtanP2 = N3.frac (1456517993728270507837378393678230435490161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_355f63d343136ffb
  have hBridge3 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge10 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1456517993728270507837378393678230435490161 : Int) * (1206862872793869033369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1757817490186863064447134309650266151289889168443402024780182409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E2AtanP2 * (q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (1757817490186863064447134309650266151289889168443402024780182409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1757817490186863064447134309650266151289889168443402024780182409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1757817490186863064447134309650266151289889168443402024780182409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082E2AtanP2 * (q11EdgeS004G000082E2AtanDown ^ 2)) = q11EdgeS004G000082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E2AtanDown ^ 2) 2 q11EdgeS004G000082E2AtanP2 q11EdgeS004G000082E2AtanP3 q11EdgeS004G000082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cc7514d93fa74f71 : q11EdgeS004G000082E2AtanP4 = N3.frac (2121444666054226246403156229269273187714274064367380163732132894607719441740327805921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanP4_exact : (q11EdgeS004G000082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G000082E2AtanP4 = N3.frac (2121444666054226246403156229269273187714274064367380163732132894607719441740327805921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc7514d93fa74f71
  have hBridge2 : q11EdgeS004G000082E2AtanP3 = N3.frac (1757817490186863064447134309650266151289889168443402024780182409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29c9b65e33dd6ae8
  have hBridge3 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge10 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1757817490186863064447134309650266151289889168443402024780182409 : Int) * (1206862872793869033369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2121444666054226246403156229269273187714274064367380163732132894607719441740327805921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E2AtanP3 * (q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (2121444666054226246403156229269273187714274064367380163732132894607719441740327805921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2121444666054226246403156229269273187714274064367380163732132894607719441740327805921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2121444666054226246403156229269273187714274064367380163732132894607719441740327805921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082E2AtanP3 * (q11EdgeS004G000082E2AtanDown ^ 2)) = q11EdgeS004G000082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E2AtanDown ^ 2) 3 q11EdgeS004G000082E2AtanP3 q11EdgeS004G000082E2AtanP4 q11EdgeS004G000082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_71b66fb5b3ab43c6 : q11EdgeS004G000082E2AtanP5 = N3.frac (2560292804147433621858182394289908349478132763461449325560471120948918891315846879735219011503696904777849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanP5_exact : (q11EdgeS004G000082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G000082E2AtanP5 = N3.frac (2560292804147433621858182394289908349478132763461449325560471120948918891315846879735219011503696904777849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_71b66fb5b3ab43c6
  have hBridge2 : q11EdgeS004G000082E2AtanP4 = N3.frac (2121444666054226246403156229269273187714274064367380163732132894607719441740327805921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc7514d93fa74f71
  have hBridge3 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge10 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2121444666054226246403156229269273187714274064367380163732132894607719441740327805921 : Int) * (1206862872793869033369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2560292804147433621858182394289908349478132763461449325560471120948918891315846879735219011503696904777849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E2AtanP4 * (q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (2560292804147433621858182394289908349478132763461449325560471120948918891315846879735219011503696904777849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2560292804147433621858182394289908349478132763461449325560471120948918891315846879735219011503696904777849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2560292804147433621858182394289908349478132763461449325560471120948918891315846879735219011503696904777849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082E2AtanP4 * (q11EdgeS004G000082E2AtanDown ^ 2)) = q11EdgeS004G000082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E2AtanDown ^ 2) 4 q11EdgeS004G000082E2AtanP4 q11EdgeS004G000082E2AtanP5 q11EdgeS004G000082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66e75d2b86891a7e : q11EdgeS004G000082E2AtanP6 = N3.frac (3089922328806842425875257544619201118226182574660188886860562685279939811412456950663979546659365796445656919088276223313043281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanP6_exact : (q11EdgeS004G000082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G000082E2AtanP6 = N3.frac (3089922328806842425875257544619201118226182574660188886860562685279939811412456950663979546659365796445656919088276223313043281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_66e75d2b86891a7e
  have hBridge2 : q11EdgeS004G000082E2AtanP5 = N3.frac (2560292804147433621858182394289908349478132763461449325560471120948918891315846879735219011503696904777849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_71b66fb5b3ab43c6
  have hBridge3 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34739931963 : Int) * (-34739931963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1206862872793869033369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E2AtanDown ^ 2) = (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanDown) := pow_two q11EdgeS004G000082E2AtanDown
  have hBridge10 : (q11EdgeS004G000082E2AtanDown ^ 2) = N3.frac (1206862872793869033369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2560292804147433621858182394289908349478132763461449325560471120948918891315846879735219011503696904777849 : Int) * (1206862872793869033369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3089922328806842425875257544619201118226182574660188886860562685279939811412456950663979546659365796445656919088276223313043281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E2AtanP5 * (q11EdgeS004G000082E2AtanDown ^ 2)) = N3.frac (3089922328806842425875257544619201118226182574660188886860562685279939811412456950663979546659365796445656919088276223313043281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3089922328806842425875257544619201118226182574660188886860562685279939811412456950663979546659365796445656919088276223313043281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3089922328806842425875257544619201118226182574660188886860562685279939811412456950663979546659365796445656919088276223313043281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082E2AtanP5 * (q11EdgeS004G000082E2AtanDown ^ 2)) = q11EdgeS004G000082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E2AtanDown ^ 2) 5 q11EdgeS004G000082E2AtanP5 q11EdgeS004G000082E2AtanP6 q11EdgeS004G000082E2AtanP5_exact hBridge19
def q11EdgeS004G000082E2AtanSeries : QI := ⟨((-49328035917938595466142480936371373049251708291605450059250096926831695630230710066276139867660160364544672967444143926700419667651778196316585959708617928033 : Rat) / (455 * 2 ^ 520)), ((-49328035916518199868234646067933450850632035374727694052996157920967000129402640260296628164501154709879467321762526053672579652516665528163309527625255555743 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS004G000082E2AtanShifted : QI := ⟨((64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487 : Rat) / (43392181396484375 * 2 ^ 520)), ((12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS004G000082E2AtanPositive : QI := ⟨((64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487 : Rat) / (43392181396484375 * 2 ^ 520)), ((12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS004G000082E2AtanValue : QI := ⟨((475057558621 : Rat) / 1099511627776), ((475057558623 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aaa388d008848281 : q11EdgeS004G000082E2AtanSeries.lo = N3.frac (-49328035917938595466142480936371373049251708291605450059250096926831695630230710066276139867660160364544672967444143926700419667651778196316585959708617928033) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b9d562e343ae486 : q11EdgeS004G000082E2AtanSeries.hi = N3.frac (-49328035916518199868234646067933450850632035374727694052996157920967000129402640260296628164501154709879467321762526053672579652516665528163309527625255555743) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanSeries_exact : atser q11EdgeS004G000082E2AtanRatio = q11EdgeS004G000082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082E2AtanRatio q11EdgeS004G000082E2AtanDown q11EdgeS004G000082E2AtanUp q11EdgeS004G000082E2AtanH0 q11EdgeS004G000082E2AtanP6 q11EdgeS004G000082E2AtanSeries
    q11EdgeS004G000082E2AtanDown_exact q11EdgeS004G000082E2AtanUp_exact q11EdgeS004G000082E2AtanH0_exact q11EdgeS004G000082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082E2AtanDown = N3.frac (-34739931963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082E2AtanUp = N3.frac (-17369965981) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G000082E2AtanH0 = N3.frac (90348688894063371623781793775845231659380695993897141815078017084482755823369019669079127422066806005173270309643223273087) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_12cd23a22954e251
  have hBridge7 : q11EdgeS004G000082E2AtanP6 = N3.frac (3089922328806842425875257544619201118226182574660188886860562685279939811412456950663979546659365796445656919088276223313043281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_66e75d2b86891a7e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-34739931963 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34739931962 rfl
  have hBridge11 : q11EdgeS004G000082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-34739931963 : Int) * (90348688894063371623781793775845231659380695993897141815078017084482755823369019669079127422066806005173270309643223273087 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (-3138707305126015244820564348530960220664858969543573369875972641051882560350581788745817661506008425460439236583213519311060548979781 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanH0) = N3.frac (-3138707305126015244820564348530960220664858969543573369875972641051882560350581788745817661506008425460439236583213519311060548979781) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G000082E2AtanDown) = N3.frac (34739931963) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-34739931963) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (34739931963 : Int) * (3089922328806842425875257544619201118226182574660188886860562685279939811412456950663979546659365796445656919088276223313043281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (107343691473704220843768317825173483590591101888911129774264652354521690657203805396733097125769951705251428595966911988845718032414290603 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G000082E2AtanDown) * q11EdgeS004G000082E2AtanP6) = N3.frac (107343691473704220843768317825173483590591101888911129774264652354521690657203805396733097125769951705251428595966911988845718032414290603) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (107343691473704220843768317825173483590591101888911129774264652354521690657203805396733097125769951705251428595966911988845718032414290603 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (107343691473704220843768317825173483590591101888911129774264652354521690657203805396733097125769951705251428595966911988845718032414290603 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G000082E2AtanDown) * q11EdgeS004G000082E2AtanP6) / (13 : Rat)) = N3.frac (107343691473704220843768317825173483590591101888911129774264652354521690657203805396733097125769951705251428595966911988845718032414290603) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-3138707305126015244820564348530960220664858969543573369875972641051882560350581788745817661506008425460439236583213519311060548979781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (107343691473704220843768317825173483590591101888911129774264652354521690657203805396733097125769951705251428595966911988845718032414290603 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-49328035917938595466142480936371373049251708291605450059250096926831695630230710066276139867660160364544672967444143926700419667651778196316585959708617928033 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanH0) - (((-q11EdgeS004G000082E2AtanDown) * q11EdgeS004G000082E2AtanP6) / (13 : Rat))) = N3.frac (-49328035917938595466142480936371373049251708291605450059250096926831695630230710066276139867660160364544672967444143926700419667651778196316585959708617928033) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-3138707305126015244820564348530960220664858969543573369875972641051882560350581788745817661506008425460439236583213519311060548979781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (107343691473704220843768317825173483590591101888911129774264652354521690657203805396733097125769951705251428595966911988845718032414290603 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-49328035917938595458628422533212077590187926043843306207908719794607916546032184401459621521655893986773356168640247307332819665934094357097385697439617585823 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanH0) + (((-q11EdgeS004G000082E2AtanDown) * q11EdgeS004G000082E2AtanP6) / (13 : Rat))) = N3.frac (-49328035917938595458628422533212077590187926043843306207908719794607916546032184401459621521655893986773356168640247307332819665934094357097385697439617585823) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-17369965981 : Int) * 1099511627776 - (-34739931963 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G000082E2AtanUp - q11EdgeS004G000082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-49328035917938595458628422533212077590187926043843306207908719794607916546032184401459621521655893986773356168640247307332819665934094357097385697439617585823 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-49328035916518199868234646067933450850632035374727694052996157920967000129402640260296628164501154709879467321762526053672579652516665528163309527625255555743 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanH0) + (((-q11EdgeS004G000082E2AtanDown) * q11EdgeS004G000082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G000082E2AtanUp - q11EdgeS004G000082E2AtanDown)) = N3.frac (-49328035916518199868234646067933450850632035374727694052996157920967000129402640260296628164501154709879467321762526053672579652516665528163309527625255555743) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G000082E2AtanSeries.lo = N3.frac (-49328035917938595466142480936371373049251708291605450059250096926831695630230710066276139867660160364544672967444143926700419667651778196316585959708617928033) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaa388d008848281
  have hBridge53 : q11EdgeS004G000082E2AtanSeries.hi = N3.frac (-49328035916518199868234646067933450850632035374727694052996157920967000129402640260296628164501154709879467321762526053672579652516665528163309527625255555743) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b9d562e343ae486
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-49328035917938595466142480936371373049251708291605450059250096926831695630230710066276139867660160364544672967444143926700419667651778196316585959708617928033 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-49328035917938595466142480936371373049251708291605450059250096926831695630230710066276139867660160364544672967444143926700419667651778196316585959708617928033 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanH0) - (((-q11EdgeS004G000082E2AtanDown) * q11EdgeS004G000082E2AtanP6) / (13 : Rat))) = q11EdgeS004G000082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-49328035916518199868234646067933450850632035374727694052996157920967000129402640260296628164501154709879467321762526053672579652516665528163309527625255555743 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-49328035916518199868234646067933450850632035374727694052996157920967000129402640260296628164501154709879467321762526053672579652516665528163309527625255555743 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G000082E2AtanDown * q11EdgeS004G000082E2AtanH0) + (((-q11EdgeS004G000082E2AtanDown) * q11EdgeS004G000082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G000082E2AtanUp - q11EdgeS004G000082E2AtanDown)) = q11EdgeS004G000082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f6547ab0e3fc4fe8 : q11EdgeS004G000082E2AtanShifted.lo = N3.frac (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e916df18ca5540c : q11EdgeS004G000082E2AtanShifted.hi = N3.frac (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanShifted_exact : atanS q11EdgeS004G000082E2AtanReduced = q11EdgeS004G000082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082E2AtanReduced q11EdgeS004G000082E2AtanRatio q11EdgeS004G000082E2AtanIndex q11EdgeS004G000082E2AtanSeries q11EdgeS004G000082E2AtanShifted
    q11EdgeS004G000082E2AtanIndex_exact q11EdgeS004G000082E2AtanRatio_exact q11EdgeS004G000082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082E2AtanSeries.lo = N3.frac (-49328035917938595466142480936371373049251708291605450059250096926831695630230710066276139867660160364544672967444143926700419667651778196316585959708617928033) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaa388d008848281
  have hBridge9 : q11EdgeS004G000082E2AtanSeries.hi = N3.frac (-49328035916518199868234646067933450850632035374727694052996157920967000129402640260296628164501154709879467321762526053672579652516665528163309527625255555743) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b9d562e343ae486
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((463647609000806116214 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-49328035917938595466142480936371373049251708291605450059250096926831695630230710066276139867660160364544672967444143926700419667651778196316585959708617928033 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G000082E2AtanSeries.lo) = N3.frac (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt18 : ((463647609000806116215 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-49328035916518199868234646067933450850632035374727694052996157920967000129402640260296628164501154709879467321762526053672579652516665528163309527625255555743 : Int) * 1000000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G000082E2AtanSeries.hi) = N3.frac (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082E2AtanShifted.lo = N3.frac (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6547ab0e3fc4fe8
  have hBridge21 : q11EdgeS004G000082E2AtanShifted.hi = N3.frac (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e916df18ca5540c
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G000082E2AtanSeries.lo) = q11EdgeS004G000082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt27 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt28 : (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G000082E2AtanSeries.hi) = q11EdgeS004G000082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_58095c4793c78ef2 : q11EdgeS004G000082E2AtanPositive.lo = N3.frac (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_137d46490daa597f : q11EdgeS004G000082E2AtanPositive.hi = N3.frac (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E2AtanPositive_exact : atanP q11EdgeS004G000082E2AtanMagnitude = q11EdgeS004G000082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082E2AtanMagnitude q11EdgeS004G000082E2AtanReduced q11EdgeS004G000082E2AtanShifted q11EdgeS004G000082E2AtanPositive
    q11EdgeS004G000082E2AtanReduced_exact q11EdgeS004G000082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082E2AtanMagnitude = N3.frac (53590141748442683081) (116217470230000000000) := rfl
  have hInt5 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (53590141748442683081 : Int) * 1 ≤ (1 : Int) * 116217470230000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62627328481557316919 rfl
  have hBridge8 : q11EdgeS004G000082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082E2AtanShifted.lo = N3.frac (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6547ab0e3fc4fe8
  have hBridge10 : q11EdgeS004G000082E2AtanShifted.hi = N3.frac (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e916df18ca5540c
  have hBridge11 : q11EdgeS004G000082E2AtanPositive.lo = N3.frac (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58095c4793c78ef2
  have hBridge12 : q11EdgeS004G000082E2AtanPositive.hi = N3.frac (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_137d46490daa597f
  have hInt13 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt14 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt15 : (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G000082E2AtanShifted.lo = q11EdgeS004G000082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt18 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt19 : (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G000082E2AtanShifted.hi = q11EdgeS004G000082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G000082E2AtanValue_exact : atanI q11EdgeS004G000082E2AtanArgument = q11EdgeS004G000082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082E2AtanArgument q11EdgeS004G000082E2AtanMagnitude q11EdgeS004G000082E2AtanPositive q11EdgeS004G000082E2AtanValue
    q11EdgeS004G000082E2AtanMagnitude_exact q11EdgeS004G000082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082E2AtanArgument = N3.frac (53590141748442683081) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (0 : Int) * 116217470230000000000 ≤ (53590141748442683081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53590141748442683081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082E2AtanPositive.lo = N3.frac (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58095c4793c78ef2
  have hBridge10 : q11EdgeS004G000082E2AtanPositive.hi = N3.frac (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_137d46490daa597f
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (475057558621 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 70151993537270972607403313988993157493959339265993033491003976867091838875745852212450859756741528412661577622554683015792000379978603430899433404329100213377698756047142912 rfl
  have hInt13 : (64351049561421431462524730591943358926345851352860650977024224624221039283516221605480556082001488761950060170396446171564404252864238921873433508034306631115402222543141487 : Int) * 1099511627776 < ((475057558621 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78787279122003482478196817216662603931897873828966414430485780381282248860666840034737929444087110737703766505249300215127384792859181953027014600987507786622301243952857087 rfl
  have hBridge14 : (rdn q11EdgeS004G000082E2AtanPositive.lo) = N3.frac (475057558621) 1099511627776 := root129_rdn_cert (475057558621 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((475057558623 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14030398897787513028778360370324642519334570807052719075412376002242933293976258853373996074029647549820534995562371620592873180354919547243471239265661233192238144074809343 rfl
  have hInt17 : (12870209912311378188551957996137497543416945068939988566437230475088487670116202661606369371791647018566676156926504863590781068124587945571523586760694675618019115457347869 : Int) * 1099511627776 ≤ (475057558623 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15757455634067377988341665870806509765836871811939170508885575447431884253306279596063761766136080280252533829998425025591003854212637529541818361797660366807761855925190656 rfl
  have hBridge18 : (rup q11EdgeS004G000082E2AtanPositive.hi) = N3.frac (475057558623) 1099511627776 := root129_rup_cert (475057558623 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082E2AtanValue.lo = N3.frac (475057558621) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G000082E2AtanValue.hi = N3.frac (475057558623) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (475057558621 : Int) * 1099511627776 = (475057558621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082E2AtanPositive.lo) = q11EdgeS004G000082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (475057558623 : Int) * 1099511627776 = (475057558623 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082E2AtanPositive.hi) = q11EdgeS004G000082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082E2 : EV := ⟨⟨((-39572560529 : Rat) / 274877906944), ((-79145121043 : Rat) / 549755813888)⟩, ⟨((-1118992491867 : Rat) / 2199023255552), ((-559496245823 : Rat) / 1099511627776)⟩, ⟨((475057558621 : Rat) / 1099511627776), ((475057558623 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G000082E2AtU_exact : edge q11EdgeS004G000082E2U q11EdgeS004G000082Y = q11EdgeS004G000082E2 := by
  refine q11Edge082_exact q11EdgeS004G000082E2U q11EdgeS004G000082Y q11EdgeS004G000082E2LogArgument q11EdgeS004G000082E2AtanArgument q11EdgeS004G000082E2LogValue q11EdgeS004G000082E2AtanValue q11EdgeS004G000082E2
    q11EdgeS004G000082E2LogArgument_exact q11EdgeS004G000082E2AtanArgument_exact q11EdgeS004G000082E2LogValue_exact q11EdgeS004G000082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082E2U = N3.frac (53590141748442683081) (212877805902500845000) := rfl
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
  have hInt17 : 0 < (212877805902500845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212877805902500844999 rfl
  have hInt18 : (0 : Int) * 212877805902500845000 ≤ (53590141748442683081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53590141748442683081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082E2LogValue.lo = N3.frac (-1118992491867) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G000082E2LogValue.hi = N3.frac (-559496245823) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1118992491867 : Int) * (2199023255552 : Int) = (-1118992491867 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.lo) = N3.frac (-1118992491867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-559496245823 : Int) * (1099511627776 : Int) = (-559496245823 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.hi) = N3.frac (-559496245823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082E2AtanValue.lo = N3.frac (475057558621) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G000082E2AtanValue.hi = N3.frac (475057558623) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1118992491867 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3318015747419 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3318015747419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (53590141748442683081 : Int) * (-3318015747419 : Int) * (468123245770484169670330941440000 : Int) = (-177812934227749204582285960717939 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.lo) - (1 : Rat))) = N3.frac (-177812934227749204582285960717939) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (475057558621 : Int) * (365721285758190757554946048 : Int) = (86265605744644605238796875 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082E2AtanValue.lo) = N3.frac (86265605744644605238796875) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-177812934227749204582285960717939 : Int) * 365721285758190757554946048 + (86265605744644605238796875 : Int) * 468123245770484169670330941440000) * (468123245770484169670330941440000 : Int) = (-67392958874604109876625960717939 : Int) * 468123245770484169670330941440000 * 365721285758190757554946048 := rfl
  have hBridge57 : ((q11EdgeS004G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082E2AtanValue.lo)) = N3.frac (-67392958874604109876625960717939) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-559496245823 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1659007873599 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1659007873599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (53590141748442683081 : Int) * (-1659007873599 : Int) * (234061622885242084835165470720000 : Int) = (-88906467107952891627940063878519 : Int) * 212877805902500845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.hi) - (1 : Rat))) = N3.frac (-88906467107952891627940063878519) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (475057558623 : Int) * (365721285758190757554946048 : Int) = (86265605745007784833265625 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082E2AtanValue.hi) = N3.frac (86265605745007784833265625) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-88906467107952891627940063878519 : Int) * 365721285758190757554946048 + (86265605745007784833265625 : Int) * 234061622885242084835165470720000) * (234061622885242084835165470720000 : Int) = (-33696479431147909334650063878519 : Int) * 234061622885242084835165470720000 * 365721285758190757554946048 := rfl
  have hBridge77 : ((q11EdgeS004G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082E2AtanValue.hi)) = N3.frac (-33696479431147909334650063878519) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468123245770484169670330941440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-158290242116 : Int) * 468123245770484169670330941440000 ≤ (-67392958874604109876625960717939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280722265633340018702874193166336 rfl
  have hInt80 : (-67392958874604109876625960717939 : Int) * 1099511627776 < ((-158290242116 : Int)+1) * 468123245770484169670330941440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187400980137144150967456748273663 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082E2AtanValue.lo))) = N3.frac (-158290242116) 1099511627776 := root129_rdn_cert (-158290242116 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (234061622885242084835165470720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-158290242086 : Int)-1) * 234061622885242084835165470720000 < (-33696479431147909334650063878519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119128719398576996559304582496255 rfl
  have hInt84 : (-33696479431147909334650063878519 : Int) * 1099511627776 ≤ (-158290242086 : Int) * 234061622885242084835165470720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114932903486665088275860888223744 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082E2AtanValue.hi))) = N3.frac (-158290242086) 1099511627776 := root129_rup_cert (-158290242086 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082E2.g.lo = N3.frac (-39572560529) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-158290242116 : Int) * 274877906944 = (-39572560529 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082E2AtanValue.lo))) = q11EdgeS004G000082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082E2.g.hi = N3.frac (-79145121043) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-158290242086 : Int) * 549755813888 = (-79145121043 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082E2AtanValue.hi))) = q11EdgeS004G000082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082E2.l.lo = N3.frac (-1118992491867) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1118992491867 : Int) * 2199023255552 = (-1118992491867 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.lo) = q11EdgeS004G000082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082E2.l.hi = N3.frac (-559496245823) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-559496245823 : Int) * 1099511627776 = (-559496245823 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E2LogValue.hi) = q11EdgeS004G000082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082E2.a.lo = N3.frac (475057558621) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (475057558621 : Int) * 1099511627776 = (475057558621 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G000082E2AtanValue.lo = q11EdgeS004G000082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082E2.a.hi = N3.frac (475057558623) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (475057558623 : Int) * 1099511627776 = (475057558623 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G000082E2AtanValue.hi = q11EdgeS004G000082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082E2_exact : edge (q11EdgeS004G000082X - 2) q11EdgeS004G000082Y = q11EdgeS004G000082E2 := by
  rw [q11EdgeS004G000082E2U_exact]
  exact q11EdgeS004G000082E2AtU_exact

end Li2Lean.P0.Q11Data
end
