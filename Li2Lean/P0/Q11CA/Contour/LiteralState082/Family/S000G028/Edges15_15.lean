/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G028.Coordinates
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
def q11EdgeS000G028082E2U : Rat := ((2026861258040154360569 : Rat) / 5002389890224093405000)
def q11EdgeS000G028082E2LogArgument : Rat := ((4170830675964958325358250244276705262003761 : Rat) / 25023904613816217267225568754164494025000000)
def q11EdgeS000G028082E2AtanArgument : Rat := ((2026861258040154360569 : Rat) / 250328018050000000000)
theorem q11EdgeS000G028082E2U_exact : q11EdgeS000G028082X - 2 = q11EdgeS000G028082E2U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 1 - (2 : Int) * 5002389890224093405000) * (5002389890224093405000 : Int) = (2026861258040154360569 : Int) * 5002389890224093405000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082X - (2 : Rat)) = N3.frac (2026861258040154360569) (5002389890224093405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082E2U = N3.frac (2026861258040154360569) (5002389890224093405000) := rfl
  have hInt9 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2026861258040154360569 : Int) * 5002389890224093405000 = (2026861258040154360569 : Int) * 5002389890224093405000 := rfl
  have hBridge12 : (q11EdgeS000G028082X - (2 : Rat)) = q11EdgeS000G028082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082E2LogArgument_exact : q11EdgeS000G028082E2U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082E2LogArgument := by
  have hBridge1 : q11EdgeS000G028082E2U = N3.frac (2026861258040154360569) (5002389890224093405000) := rfl
  have hInt2 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2026861258040154360569 : Int) * (2026861258040154360569 : Int) * (25023904613816217267225568754164494025000000 : Int) = (4108166559344117199555750244276705262003761 : Int) * 5002389890224093405000 * 5002389890224093405000 := rfl
  have hBridge6 : (q11EdgeS000G028082E2U * q11EdgeS000G028082E2U) = N3.frac (4108166559344117199555750244276705262003761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2U ^ 2) = (q11EdgeS000G028082E2U * q11EdgeS000G028082E2U) := pow_two q11EdgeS000G028082E2U
  have hBridge8 : (q11EdgeS000G028082E2U ^ 2) = N3.frac (4108166559344117199555750244276705262003761) (25023904613816217267225568754164494025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt10 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50065603610000000 : Int) * (50065603610000000 : Int) * (1000956184552648690689022750166579761 : Int) = (2506564664833645032100000000000000 : Int) * 1000477978044818681 * 1000477978044818681 := rfl
  have hBridge14 : (q11EdgeS000G028082Y * q11EdgeS000G028082Y) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G028082Y ^ 2) = (q11EdgeS000G028082Y * q11EdgeS000G028082Y) := pow_two q11EdgeS000G028082Y
  have hBridge16 : (q11EdgeS000G028082Y ^ 2) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := hBridge15.trans hBridge14
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4108166559344117199555750244276705262003761 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 25023904613816217267225568754164494025000000) * (25023904613816217267225568754164494025000000 : Int) = (4170830675964958325358250244276705262003761 : Int) * 25023904613816217267225568754164494025000000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082E2U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (4170830675964958325358250244276705262003761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082E2LogArgument = N3.frac (4170830675964958325358250244276705262003761) (25023904613816217267225568754164494025000000) := rfl
  have hInt23 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4170830675964958325358250244276705262003761 : Int) * 25023904613816217267225568754164494025000000 = (4170830675964958325358250244276705262003761 : Int) * 25023904613816217267225568754164494025000000 := rfl
  have hBridge26 : ((q11EdgeS000G028082E2U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082E2AtanArgument_exact : q11EdgeS000G028082E2U / q11EdgeS000G028082Y = q11EdgeS000G028082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G028082E2U = N3.frac (2026861258040154360569) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2026861258040154360569 : Int) * 1000477978044818681 * (250328018050000000000 : Int) = (2026861258040154360569 : Int) * 5002389890224093405000 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082E2U / q11EdgeS000G028082Y) = N3.frac (2026861258040154360569) (250328018050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082E2AtanArgument = N3.frac (2026861258040154360569) (250328018050000000000) := rfl
  have hInt10 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2026861258040154360569 : Int) * 250328018050000000000 = (2026861258040154360569 : Int) * 250328018050000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082E2U / q11EdgeS000G028082Y) = q11EdgeS000G028082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082E2LogK : Int := -2
def q11EdgeS000G028082E2LogDown : Rat := ((366519685595 : Rat) / 549755813888)
def q11EdgeS000G028082E2LogUp : Rat := ((733039371191 : Rat) / 1099511627776)
def q11EdgeS000G028082E2LogY : Rat := ((-183236128293 : Rat) / 916275499483)
theorem q11EdgeS000G028082E2LogK_exact : logRed q11EdgeS000G028082E2LogArgument = q11EdgeS000G028082E2LogK := by
  have hBridge1 : q11EdgeS000G028082E2LogArgument = N3.frac (4170830675964958325358250244276705262003761) (25023904613816217267225568754164494025000000) := rfl
  have hInt2 : (25023904613816217267225568754164494025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2723831169328099265387359116723376503082159 : Int) * 4170830675964958325358250244276705262003761 + (453991444281269146445853414711529839253950 : Int) * 25023904613816217267225568754164494025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082E2LogArgument.num = (4170830675964958325358250244276705262003761 : Int) ∧ q11EdgeS000G028082E2LogArgument.den = (25023904613816217267225568754164494025000000 : Nat) := N3.canonical hInt2 (-2723831169328099265387359116723376503082159) (453991444281269146445853414711529839253950) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4170830675964958325358250244276705262003761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4170830675964958325358250244276705262003761 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4170830675964958325358250244276705262003761 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25023904613816217267225568754164494025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25023904613816217267225568754164494025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25023904613816217267225568754164494025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3127988076727027158403196094270561753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4170830675964958325358250244276705262003761 : Int) * 8 * (3127988076727027158403196094270561753125000 : Int) = (4170830675964958325358250244276705262003761 : Int) * 25023904613816217267225568754164494025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G028082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4170830675964958325358250244276705262003761) (3127988076727027158403196094270561753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3127988076727027158403196094270561753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127988076727027158403196094270561753124999 rfl
  have hInt42 : (4 : Int) * 3127988076727027158403196094270561753125000 < (4170830675964958325358250244276705262003761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539720986766342461966355747868773511282 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G028082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G028082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4170830675964958325358250244276705262003761 : Int) - (Nat.log2 25023904613816217267225568754164494025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS000G028082E2LogArgument (-3) he hBridge43
theorem q11EdgeS000G028082E2LogDown_exact : rdn (q11EdgeS000G028082E2LogArgument / pow2z q11EdgeS000G028082E2LogK) = q11EdgeS000G028082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G028082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G028082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G028082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G028082E2LogArgument = N3.frac (4170830675964958325358250244276705262003761) (25023904613816217267225568754164494025000000) := rfl
  have hInt11 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4170830675964958325358250244276705262003761 : Int) * 4 * (6255976153454054316806392188541123506250000 : Int) = (4170830675964958325358250244276705262003761 : Int) * 25023904613816217267225568754164494025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082E2LogArgument / pow2z q11EdgeS000G028082E2LogK) = N3.frac (4170830675964958325358250244276705262003761) (6255976153454054316806392188541123506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6255976153454054316806392188541123506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (733039371190 : Int) * 6255976153454054316806392188541123506250000 ≤ (4170830675964958325358250244276705262003761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 710804902789965575116731906311785606565536 rfl
  have hInt19 : (4170830675964958325358250244276705262003761 : Int) * 1099511627776 < ((733039371190 : Int)+1) * 6255976153454054316806392188541123506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5545171250664088741689660282229337899684463 rfl
  have hBridge20 : (rdn (q11EdgeS000G028082E2LogArgument / pow2z q11EdgeS000G028082E2LogK)) = N3.frac (733039371190) 1099511627776 := root129_rdn_cert (733039371190 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G028082E2LogDown = N3.frac (366519685595) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (733039371190 : Int) * 549755813888 = (366519685595 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G028082E2LogArgument / pow2z q11EdgeS000G028082E2LogK)) = q11EdgeS000G028082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G028082E2LogUp_exact : rup (q11EdgeS000G028082E2LogArgument / pow2z q11EdgeS000G028082E2LogK) = q11EdgeS000G028082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS000G028082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G028082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G028082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G028082E2LogArgument = N3.frac (4170830675964958325358250244276705262003761) (25023904613816217267225568754164494025000000) := rfl
  have hInt18 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4170830675964958325358250244276705262003761 : Int) * 4 * (6255976153454054316806392188541123506250000 : Int) = (4170830675964958325358250244276705262003761 : Int) * 25023904613816217267225568754164494025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G028082E2LogArgument / pow2z q11EdgeS000G028082E2LogK) = N3.frac (4170830675964958325358250244276705262003761) (6255976153454054316806392188541123506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6255976153454054316806392188541123506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((733039371191 : Int)-1) * 6255976153454054316806392188541123506250000 < (4170830675964958325358250244276705262003761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 710804902789965575116731906311785606565535 rfl
  have hInt26 : (4170830675964958325358250244276705262003761 : Int) * 1099511627776 ≤ (733039371191 : Int) * 6255976153454054316806392188541123506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5545171250664088741689660282229337899684464 rfl
  have hBridge27 : (rup (q11EdgeS000G028082E2LogArgument / pow2z q11EdgeS000G028082E2LogK)) = N3.frac (733039371191) 1099511627776 := root129_rup_cert (733039371191 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G028082E2LogUp = N3.frac (733039371191) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (733039371191 : Int) * 1099511627776 = (733039371191 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G028082E2LogArgument / pow2z q11EdgeS000G028082E2LogK)) = q11EdgeS000G028082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G028082E2LogY_exact : logCoordinate q11EdgeS000G028082E2LogDown = q11EdgeS000G028082E2LogY := by
  have hBridge1 : q11EdgeS000G028082E2LogDown = N3.frac (366519685595) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((366519685595 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-183236128293 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082E2LogDown - (1 : Rat)) = N3.frac (-183236128293) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((366519685595 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (916275499483 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082E2LogDown + (1 : Rat)) = N3.frac (916275499483) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-183236128293 : Int) * 549755813888 * (916275499483 : Int) = (-183236128293 : Int) * 549755813888 * (916275499483 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082E2LogDown - (1 : Rat)) / (q11EdgeS000G028082E2LogDown + (1 : Rat))) = N3.frac (-183236128293) (916275499483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082E2LogDown = ((q11EdgeS000G028082E2LogDown - (1 : Rat)) / (q11EdgeS000G028082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082E2LogDown = N3.frac (-183236128293) (916275499483) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt23 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-183236128293 : Int) * 916275499483 = (-183236128293 : Int) * 916275499483 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082E2LogDown = q11EdgeS000G028082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082E2LogH0 : Rat := ((162784752485340217580742194134101720201589238631489324926498645726897171657245749973399780166842960992579723876473171187628 : Rat) / 160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865)
def q11EdgeS000G028082E2LogH1 : Rat := ((196004981208201094357533070576145162962064171467132416005029161908941203038146773867585789428530561 : Rat) / 573839680906595991384833639332803028868915886992111259022723480664975247490123415221313724774104355)
def q11EdgeS000G028082E2LogH2 : Rat := ((46910103781655066899576101159737179178978218045591852618321407533345722208 : Rat) / 227833285804649866452054348830436491249996423735795278133422178856086549065)
def q11EdgeS000G028082E2LogH3 : Rat := ((8002546336011543210667829337454512122563092060871 : Rat) / 54274398771310150329591231459798329662540440533117)
def q11EdgeS000G028082E2LogH4 : Rat := ((9537348008887311261784820 : Rat) / 83116518304329292193461611)
def q11EdgeS000G028082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082E2LogP1 : Rat := ((33575478711808755093849 : Rat) / 839560790952821133267289)
def q11EdgeS000G028082E2LogP2 : Rat := ((1127312770727122900393533897899104704797634801 : Rat) / 704862321705326627657028979997380904708317409521)
def q11EdgeS000G028082E2LogP3 : Rat := ((37850065935098658878130261412245767228521080033589910085035983439049 : Rat) / 591774768323765886888452854105029847402588113599468254892005659366458569)
def q11EdgeS000G028082E2LogP4 : Rat := ((1270834083044462762474845289335778828903178723435280765676570709429941013942629083766309601 : Rat) / 496830892559823369164358129292470154864862239820009748071622061181796751073699926598540021449441)
def q11EdgeS000G028082E2LogP5 : Rat := ((42668862701500359086005550026217206697921702074572523756487799877273570981701993431386868909553622914741144744249 : Rat) / 417119737127321404167139756200191988760550106651935398356605561715115696986219547042995275616085550082287839629852635449)
def q11EdgeS000G028082E2LogP6 : Rat := ((1432627491291315914309616781518810933821944877363130603366072592357862267831450568583345415037017119393985374029411270626215793098024401 : Rat) / 350197376424646789304281208746550218905919892218626872880423067473772699541987807642625231294511715870411214725514019385327567808375824793527761)
theorem q11EdgeS000G028082E2LogH6_exact : hsum (q11EdgeS000G028082E2LogY ^ 2) 6 0 = q11EdgeS000G028082E2LogH6 := by
  have hBridge1 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt2 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge6 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge8 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082E2LogH5_exact : hsum (q11EdgeS000G028082E2LogY ^ 2) 5 1 = q11EdgeS000G028082E2LogH5 := by
  have hBridge1 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt2 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge6 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge8 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33575478711808755093849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 839560790952821133267289 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH6)) = q11EdgeS000G028082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082E2LogY ^ 2) 5 0 q11EdgeS000G028082E2LogH6 q11EdgeS000G028082E2LogH5 q11EdgeS000G028082E2LogH6_exact hBridge32
theorem q11EdgeS000G028082E2LogH4_exact : hsum (q11EdgeS000G028082E2LogY ^ 2) 4 2 = q11EdgeS000G028082E2LogH4 := by
  have hBridge1 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt2 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge6 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge8 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E2LogH4 = N3.frac (9537348008887311261784820) (83116518304329292193461611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9235168700481032465940179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33575478711808755093849 : Int) * (1 : Int) * (9235168700481032465940179 : Int) = (33575478711808755093849 : Int) * 839560790952821133267289 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH5) = N3.frac (33575478711808755093849) (9235168700481032465940179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9235168700481032465940179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83116518304329292193461611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9235168700481032465940179 + (33575478711808755093849 : Int) * 9) * (83116518304329292193461611 : Int) = (9537348008887311261784820 : Int) * 9 * 9235168700481032465940179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH5)) = N3.frac (9537348008887311261784820) (83116518304329292193461611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83116518304329292193461611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83116518304329292193461611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9537348008887311261784820 : Int) * 83116518304329292193461611 = (9537348008887311261784820 : Int) * 83116518304329292193461611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH5)) = q11EdgeS000G028082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082E2LogY ^ 2) 4 1 q11EdgeS000G028082E2LogH5 q11EdgeS000G028082E2LogH4 q11EdgeS000G028082E2LogH5_exact hBridge32
theorem q11EdgeS000G028082E2LogH3_exact : hsum (q11EdgeS000G028082E2LogY ^ 2) 3 3 = q11EdgeS000G028082E2LogH3 := by
  have hBridge1 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt2 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge6 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge8 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E2LogH3 = N3.frac (8002546336011543210667829337454512122563092060871) (54274398771310150329591231459798329662540440533117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082E2LogH4 = N3.frac (9537348008887311261784820) (83116518304329292193461611) := rfl
  have hInt19 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83116518304329292193461611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7753485538758592904227318779971189951791491504731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33575478711808755093849 : Int) * (9537348008887311261784820 : Int) * (7753485538758592904227318779971189951791491504731 : Int) = (35580113893278615205787222497617452967371508020 : Int) * 839560790952821133267289 * 83116518304329292193461611 := rfl
  have hBridge23 : ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH4) = N3.frac (35580113893278615205787222497617452967371508020) (7753485538758592904227318779971189951791491504731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7753485538758592904227318779971189951791491504731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54274398771310150329591231459798329662540440533117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7753485538758592904227318779971189951791491504731 + (35580113893278615205787222497617452967371508020 : Int) * 7) * (54274398771310150329591231459798329662540440533117 : Int) = (8002546336011543210667829337454512122563092060871 : Int) * 7 * 7753485538758592904227318779971189951791491504731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH4)) = N3.frac (8002546336011543210667829337454512122563092060871) (54274398771310150329591231459798329662540440533117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54274398771310150329591231459798329662540440533117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54274398771310150329591231459798329662540440533117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8002546336011543210667829337454512122563092060871 : Int) * 54274398771310150329591231459798329662540440533117 = (8002546336011543210667829337454512122563092060871 : Int) * 54274398771310150329591231459798329662540440533117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH4)) = q11EdgeS000G028082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082E2LogY ^ 2) 3 2 q11EdgeS000G028082E2LogH4 q11EdgeS000G028082E2LogH3 q11EdgeS000G028082E2LogH4_exact hBridge32
theorem q11EdgeS000G028082E2LogH2_exact : hsum (q11EdgeS000G028082E2LogY ^ 2) 2 4 = q11EdgeS000G028082E2LogH2 := by
  have hBridge1 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt2 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge6 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge8 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E2LogH2 = N3.frac (46910103781655066899576101159737179178978218045591852618321407533345722208) (227833285804649866452054348830436491249996423735795278133422178856086549065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082E2LogH3 = N3.frac (8002546336011543210667829337454512122563092060871) (54274398771310150329591231459798329662540440533117) := rfl
  have hInt19 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54274398771310150329591231459798329662540440533117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45566657160929973290410869766087298249999284747159055626684435771217309813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33575478711808755093849 : Int) * (8002546336011543210667829337454512122563092060871 : Int) * (45566657160929973290410869766087298249999284747159055626684435771217309813 : Int) = (268689324145018721833046278729976185795786659686559398327394352425682479 : Int) * 839560790952821133267289 * 54274398771310150329591231459798329662540440533117 := rfl
  have hBridge23 : ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH3) = N3.frac (268689324145018721833046278729976185795786659686559398327394352425682479) (45566657160929973290410869766087298249999284747159055626684435771217309813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45566657160929973290410869766087298249999284747159055626684435771217309813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (227833285804649866452054348830436491249996423735795278133422178856086549065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45566657160929973290410869766087298249999284747159055626684435771217309813 + (268689324145018721833046278729976185795786659686559398327394352425682479 : Int) * 5) * (227833285804649866452054348830436491249996423735795278133422178856086549065 : Int) = (46910103781655066899576101159737179178978218045591852618321407533345722208 : Int) * 5 * 45566657160929973290410869766087298249999284747159055626684435771217309813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH3)) = N3.frac (46910103781655066899576101159737179178978218045591852618321407533345722208) (227833285804649866452054348830436491249996423735795278133422178856086549065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (227833285804649866452054348830436491249996423735795278133422178856086549065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227833285804649866452054348830436491249996423735795278133422178856086549065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46910103781655066899576101159737179178978218045591852618321407533345722208 : Int) * 227833285804649866452054348830436491249996423735795278133422178856086549065 = (46910103781655066899576101159737179178978218045591852618321407533345722208 : Int) * 227833285804649866452054348830436491249996423735795278133422178856086549065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH3)) = q11EdgeS000G028082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082E2LogY ^ 2) 2 3 q11EdgeS000G028082E2LogH3 q11EdgeS000G028082E2LogH2 q11EdgeS000G028082E2LogH3_exact hBridge32
theorem q11EdgeS000G028082E2LogH1_exact : hsum (q11EdgeS000G028082E2LogY ^ 2) 1 5 = q11EdgeS000G028082E2LogH1 := by
  have hBridge1 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt2 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge6 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge8 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E2LogH1 = N3.frac (196004981208201094357533070576145162962064171467132416005029161908941203038146773867585789428530561) (573839680906595991384833639332803028868915886992111259022723480664975247490123415221313724774104355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082E2LogH2 = N3.frac (46910103781655066899576101159737179178978218045591852618321407533345722208) (227833285804649866452054348830436491249996423735795278133422178856086549065) := rfl
  have hInt19 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (227833285804649866452054348830436491249996423735795278133422178856086549065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191279893635531997128277879777601009622971962330703753007574493554991749163374471740437908258034785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33575478711808755093849 : Int) * (46910103781655066899576101159737179178978218045591852618321407533345722208 : Int) * (191279893635531997128277879777601009622971962330703753007574493554991749163374471740437908258034785 : Int) = (1575029190889699076418396932848051113030736378809554332484889451316484624924100709049293723498592 : Int) * 839560790952821133267289 * 227833285804649866452054348830436491249996423735795278133422178856086549065 := rfl
  have hBridge23 : ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH2) = N3.frac (1575029190889699076418396932848051113030736378809554332484889451316484624924100709049293723498592) (191279893635531997128277879777601009622971962330703753007574493554991749163374471740437908258034785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191279893635531997128277879777601009622971962330703753007574493554991749163374471740437908258034785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (573839680906595991384833639332803028868915886992111259022723480664975247490123415221313724774104355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191279893635531997128277879777601009622971962330703753007574493554991749163374471740437908258034785 + (1575029190889699076418396932848051113030736378809554332484889451316484624924100709049293723498592 : Int) * 3) * (573839680906595991384833639332803028868915886992111259022723480664975247490123415221313724774104355 : Int) = (196004981208201094357533070576145162962064171467132416005029161908941203038146773867585789428530561 : Int) * 3 * 191279893635531997128277879777601009622971962330703753007574493554991749163374471740437908258034785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH2)) = N3.frac (196004981208201094357533070576145162962064171467132416005029161908941203038146773867585789428530561) (573839680906595991384833639332803028868915886992111259022723480664975247490123415221313724774104355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (573839680906595991384833639332803028868915886992111259022723480664975247490123415221313724774104355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (573839680906595991384833639332803028868915886992111259022723480664975247490123415221313724774104355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196004981208201094357533070576145162962064171467132416005029161908941203038146773867585789428530561 : Int) * 573839680906595991384833639332803028868915886992111259022723480664975247490123415221313724774104355 = (196004981208201094357533070576145162962064171467132416005029161908941203038146773867585789428530561 : Int) * 573839680906595991384833639332803028868915886992111259022723480664975247490123415221313724774104355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH2)) = q11EdgeS000G028082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082E2LogY ^ 2) 1 4 q11EdgeS000G028082E2LogH2 q11EdgeS000G028082E2LogH1 q11EdgeS000G028082E2LogH2_exact hBridge32
theorem q11EdgeS000G028082E2LogH0_exact : hsum (q11EdgeS000G028082E2LogY ^ 2) 0 6 = q11EdgeS000G028082E2LogH0 := by
  have hBridge1 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt2 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge6 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge8 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082E2LogH0 = N3.frac (162784752485340217580742194134101720201589238631489324926498645726897171657245749973399780166842960992579723876473171187628) (160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082E2LogH1 = N3.frac (196004981208201094357533070576145162962064171467132416005029161908941203038146773867585789428530561) (573839680906595991384833639332803028868915886992111259022723480664975247490123415221313724774104355) := rfl
  have hInt19 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (573839680906595991384833639332803028868915886992111259022723480664975247490123415221313724774104355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33575478711808755093849 : Int) * (196004981208201094357533070576145162962064171467132416005029161908941203038146773867585789428530561 : Int) * (160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 : Int) = (2193653691321476976393387997027804528777447570494196559205504466577628317551224361846599054650024210898905618979906539763 : Int) * 839560790952821133267289 * 573839680906595991384833639332803028868915886992111259022723480664975247490123415221313724774104355 := rfl
  have hBridge23 : ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH1) = N3.frac (2193653691321476976393387997027804528777447570494196559205504466577628317551224361846599054650024210898905618979906539763) (160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 + (2193653691321476976393387997027804528777447570494196559205504466577628317551224361846599054650024210898905618979906539763 : Int) * 1) * (160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 : Int) = (162784752485340217580742194134101720201589238631489324926498645726897171657245749973399780166842960992579723876473171187628 : Int) * 1 * 160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH1)) = N3.frac (162784752485340217580742194134101720201589238631489324926498645726897171657245749973399780166842960992579723876473171187628) (160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162784752485340217580742194134101720201589238631489324926498645726897171657245749973399780166842960992579723876473171187628 : Int) * 160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 = (162784752485340217580742194134101720201589238631489324926498645726897171657245749973399780166842960992579723876473171187628 : Int) * 160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082E2LogY ^ 2) * q11EdgeS000G028082E2LogH1)) = q11EdgeS000G028082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082E2LogY ^ 2) 0 5 q11EdgeS000G028082E2LogH1 q11EdgeS000G028082E2LogH0 q11EdgeS000G028082E2LogH1_exact hBridge32
theorem q11EdgeS000G028082E2LogP0_exact : (q11EdgeS000G028082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082E2LogP0 := by
  have hBridge1 : q11EdgeS000G028082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082E2LogP1_exact : (q11EdgeS000G028082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082E2LogP1 := by
  have hBridge1 : q11EdgeS000G028082E2LogP1 = N3.frac (33575478711808755093849) (839560790952821133267289) := rfl
  have hBridge2 : q11EdgeS000G028082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt4 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge8 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge10 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33575478711808755093849 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 1 * 839560790952821133267289 := rfl
  have hBridge15 : (q11EdgeS000G028082E2LogP0 * (q11EdgeS000G028082E2LogY ^ 2)) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33575478711808755093849 : Int) * 839560790952821133267289 = (33575478711808755093849 : Int) * 839560790952821133267289 := rfl
  have hBridge19 : (q11EdgeS000G028082E2LogP0 * (q11EdgeS000G028082E2LogY ^ 2)) = q11EdgeS000G028082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E2LogY ^ 2) 0 q11EdgeS000G028082E2LogP0 q11EdgeS000G028082E2LogP1 q11EdgeS000G028082E2LogP0_exact hBridge19
theorem q11EdgeS000G028082E2LogP2_exact : (q11EdgeS000G028082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082E2LogP2 := by
  have hBridge1 : q11EdgeS000G028082E2LogP2 = N3.frac (1127312770727122900393533897899104704797634801) (704862321705326627657028979997380904708317409521) := rfl
  have hBridge2 : q11EdgeS000G028082E2LogP1 = N3.frac (33575478711808755093849) (839560790952821133267289) := rfl
  have hBridge3 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt4 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge8 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge10 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge9.trans hBridge8
  have hInt11 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (704862321705326627657028979997380904708317409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33575478711808755093849 : Int) * (33575478711808755093849 : Int) * (704862321705326627657028979997380904708317409521 : Int) = (1127312770727122900393533897899104704797634801 : Int) * 839560790952821133267289 * 839560790952821133267289 := rfl
  have hBridge15 : (q11EdgeS000G028082E2LogP1 * (q11EdgeS000G028082E2LogY ^ 2)) = N3.frac (1127312770727122900393533897899104704797634801) (704862321705326627657028979997380904708317409521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704862321705326627657028979997380904708317409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (704862321705326627657028979997380904708317409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1127312770727122900393533897899104704797634801 : Int) * 704862321705326627657028979997380904708317409521 = (1127312770727122900393533897899104704797634801 : Int) * 704862321705326627657028979997380904708317409521 := rfl
  have hBridge19 : (q11EdgeS000G028082E2LogP1 * (q11EdgeS000G028082E2LogY ^ 2)) = q11EdgeS000G028082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E2LogY ^ 2) 1 q11EdgeS000G028082E2LogP1 q11EdgeS000G028082E2LogP2 q11EdgeS000G028082E2LogP1_exact hBridge19
theorem q11EdgeS000G028082E2LogP3_exact : (q11EdgeS000G028082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082E2LogP3 := by
  have hBridge1 : q11EdgeS000G028082E2LogP3 = N3.frac (37850065935098658878130261412245767228521080033589910085035983439049) (591774768323765886888452854105029847402588113599468254892005659366458569) := rfl
  have hBridge2 : q11EdgeS000G028082E2LogP2 = N3.frac (1127312770727122900393533897899104704797634801) (704862321705326627657028979997380904708317409521) := rfl
  have hBridge3 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt4 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge8 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge10 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge9.trans hBridge8
  have hInt11 : (704862321705326627657028979997380904708317409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (591774768323765886888452854105029847402588113599468254892005659366458569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1127312770727122900393533897899104704797634801 : Int) * (33575478711808755093849 : Int) * (591774768323765886888452854105029847402588113599468254892005659366458569 : Int) = (37850065935098658878130261412245767228521080033589910085035983439049 : Int) * 704862321705326627657028979997380904708317409521 * 839560790952821133267289 := rfl
  have hBridge15 : (q11EdgeS000G028082E2LogP2 * (q11EdgeS000G028082E2LogY ^ 2)) = N3.frac (37850065935098658878130261412245767228521080033589910085035983439049) (591774768323765886888452854105029847402588113599468254892005659366458569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (591774768323765886888452854105029847402588113599468254892005659366458569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591774768323765886888452854105029847402588113599468254892005659366458569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37850065935098658878130261412245767228521080033589910085035983439049 : Int) * 591774768323765886888452854105029847402588113599468254892005659366458569 = (37850065935098658878130261412245767228521080033589910085035983439049 : Int) * 591774768323765886888452854105029847402588113599468254892005659366458569 := rfl
  have hBridge19 : (q11EdgeS000G028082E2LogP2 * (q11EdgeS000G028082E2LogY ^ 2)) = q11EdgeS000G028082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E2LogY ^ 2) 2 q11EdgeS000G028082E2LogP2 q11EdgeS000G028082E2LogP3 q11EdgeS000G028082E2LogP2_exact hBridge19
theorem q11EdgeS000G028082E2LogP4_exact : (q11EdgeS000G028082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082E2LogP4 := by
  have hBridge1 : q11EdgeS000G028082E2LogP4 = N3.frac (1270834083044462762474845289335778828903178723435280765676570709429941013942629083766309601) (496830892559823369164358129292470154864862239820009748071622061181796751073699926598540021449441) := rfl
  have hBridge2 : q11EdgeS000G028082E2LogP3 = N3.frac (37850065935098658878130261412245767228521080033589910085035983439049) (591774768323765886888452854105029847402588113599468254892005659366458569) := rfl
  have hBridge3 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt4 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge8 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge10 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge9.trans hBridge8
  have hInt11 : (591774768323765886888452854105029847402588113599468254892005659366458569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (496830892559823369164358129292470154864862239820009748071622061181796751073699926598540021449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37850065935098658878130261412245767228521080033589910085035983439049 : Int) * (33575478711808755093849 : Int) * (496830892559823369164358129292470154864862239820009748071622061181796751073699926598540021449441 : Int) = (1270834083044462762474845289335778828903178723435280765676570709429941013942629083766309601 : Int) * 591774768323765886888452854105029847402588113599468254892005659366458569 * 839560790952821133267289 := rfl
  have hBridge15 : (q11EdgeS000G028082E2LogP3 * (q11EdgeS000G028082E2LogY ^ 2)) = N3.frac (1270834083044462762474845289335778828903178723435280765676570709429941013942629083766309601) (496830892559823369164358129292470154864862239820009748071622061181796751073699926598540021449441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (496830892559823369164358129292470154864862239820009748071622061181796751073699926598540021449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (496830892559823369164358129292470154864862239820009748071622061181796751073699926598540021449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1270834083044462762474845289335778828903178723435280765676570709429941013942629083766309601 : Int) * 496830892559823369164358129292470154864862239820009748071622061181796751073699926598540021449441 = (1270834083044462762474845289335778828903178723435280765676570709429941013942629083766309601 : Int) * 496830892559823369164358129292470154864862239820009748071622061181796751073699926598540021449441 := rfl
  have hBridge19 : (q11EdgeS000G028082E2LogP3 * (q11EdgeS000G028082E2LogY ^ 2)) = q11EdgeS000G028082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E2LogY ^ 2) 3 q11EdgeS000G028082E2LogP3 q11EdgeS000G028082E2LogP4 q11EdgeS000G028082E2LogP3_exact hBridge19
theorem q11EdgeS000G028082E2LogP5_exact : (q11EdgeS000G028082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082E2LogP5 := by
  have hBridge1 : q11EdgeS000G028082E2LogP5 = N3.frac (42668862701500359086005550026217206697921702074572523756487799877273570981701993431386868909553622914741144744249) (417119737127321404167139756200191988760550106651935398356605561715115696986219547042995275616085550082287839629852635449) := rfl
  have hBridge2 : q11EdgeS000G028082E2LogP4 = N3.frac (1270834083044462762474845289335778828903178723435280765676570709429941013942629083766309601) (496830892559823369164358129292470154864862239820009748071622061181796751073699926598540021449441) := rfl
  have hBridge3 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt4 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge8 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge10 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge9.trans hBridge8
  have hInt11 : (496830892559823369164358129292470154864862239820009748071622061181796751073699926598540021449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (417119737127321404167139756200191988760550106651935398356605561715115696986219547042995275616085550082287839629852635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1270834083044462762474845289335778828903178723435280765676570709429941013942629083766309601 : Int) * (33575478711808755093849 : Int) * (417119737127321404167139756200191988760550106651935398356605561715115696986219547042995275616085550082287839629852635449 : Int) = (42668862701500359086005550026217206697921702074572523756487799877273570981701993431386868909553622914741144744249 : Int) * 496830892559823369164358129292470154864862239820009748071622061181796751073699926598540021449441 * 839560790952821133267289 := rfl
  have hBridge15 : (q11EdgeS000G028082E2LogP4 * (q11EdgeS000G028082E2LogY ^ 2)) = N3.frac (42668862701500359086005550026217206697921702074572523756487799877273570981701993431386868909553622914741144744249) (417119737127321404167139756200191988760550106651935398356605561715115696986219547042995275616085550082287839629852635449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (417119737127321404167139756200191988760550106651935398356605561715115696986219547042995275616085550082287839629852635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (417119737127321404167139756200191988760550106651935398356605561715115696986219547042995275616085550082287839629852635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42668862701500359086005550026217206697921702074572523756487799877273570981701993431386868909553622914741144744249 : Int) * 417119737127321404167139756200191988760550106651935398356605561715115696986219547042995275616085550082287839629852635449 = (42668862701500359086005550026217206697921702074572523756487799877273570981701993431386868909553622914741144744249 : Int) * 417119737127321404167139756200191988760550106651935398356605561715115696986219547042995275616085550082287839629852635449 := rfl
  have hBridge19 : (q11EdgeS000G028082E2LogP4 * (q11EdgeS000G028082E2LogY ^ 2)) = q11EdgeS000G028082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E2LogY ^ 2) 4 q11EdgeS000G028082E2LogP4 q11EdgeS000G028082E2LogP5 q11EdgeS000G028082E2LogP4_exact hBridge19
theorem q11EdgeS000G028082E2LogP6_exact : (q11EdgeS000G028082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082E2LogP6 := by
  have hBridge1 : q11EdgeS000G028082E2LogP6 = N3.frac (1432627491291315914309616781518810933821944877363130603366072592357862267831450568583345415037017119393985374029411270626215793098024401) (350197376424646789304281208746550218905919892218626872880423067473772699541987807642625231294511715870411214725514019385327567808375824793527761) := rfl
  have hBridge2 : q11EdgeS000G028082E2LogP5 = N3.frac (42668862701500359086005550026217206697921702074572523756487799877273570981701993431386868909553622914741144744249) (417119737127321404167139756200191988760550106651935398356605561715115696986219547042995275616085550082287839629852635449) := rfl
  have hBridge3 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hInt4 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge8 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge10 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge9.trans hBridge8
  have hInt11 : (417119737127321404167139756200191988760550106651935398356605561715115696986219547042995275616085550082287839629852635449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (350197376424646789304281208746550218905919892218626872880423067473772699541987807642625231294511715870411214725514019385327567808375824793527761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42668862701500359086005550026217206697921702074572523756487799877273570981701993431386868909553622914741144744249 : Int) * (33575478711808755093849 : Int) * (350197376424646789304281208746550218905919892218626872880423067473772699541987807642625231294511715870411214725514019385327567808375824793527761 : Int) = (1432627491291315914309616781518810933821944877363130603366072592357862267831450568583345415037017119393985374029411270626215793098024401 : Int) * 417119737127321404167139756200191988760550106651935398356605561715115696986219547042995275616085550082287839629852635449 * 839560790952821133267289 := rfl
  have hBridge15 : (q11EdgeS000G028082E2LogP5 * (q11EdgeS000G028082E2LogY ^ 2)) = N3.frac (1432627491291315914309616781518810933821944877363130603366072592357862267831450568583345415037017119393985374029411270626215793098024401) (350197376424646789304281208746550218905919892218626872880423067473772699541987807642625231294511715870411214725514019385327567808375824793527761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (350197376424646789304281208746550218905919892218626872880423067473772699541987807642625231294511715870411214725514019385327567808375824793527761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (350197376424646789304281208746550218905919892218626872880423067473772699541987807642625231294511715870411214725514019385327567808375824793527761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1432627491291315914309616781518810933821944877363130603366072592357862267831450568583345415037017119393985374029411270626215793098024401 : Int) * 350197376424646789304281208746550218905919892218626872880423067473772699541987807642625231294511715870411214725514019385327567808375824793527761 = (1432627491291315914309616781518810933821944877363130603366072592357862267831450568583345415037017119393985374029411270626215793098024401 : Int) * 350197376424646789304281208746550218905919892218626872880423067473772699541987807642625231294511715870411214725514019385327567808375824793527761 := rfl
  have hBridge19 : (q11EdgeS000G028082E2LogP5 * (q11EdgeS000G028082E2LogY ^ 2)) = q11EdgeS000G028082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E2LogY ^ 2) 5 q11EdgeS000G028082E2LogP5 q11EdgeS000G028082E2LogP6 q11EdgeS000G028082E2LogP5_exact hBridge19
def q11EdgeS000G028082E2LogPositive : QI := ⟨((-1970012944339 : Rat) / 1099511627776), ((-1970012940589 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082E2LogPositive_exact : logPos q11EdgeS000G028082E2LogArgument q11EdgeS000G028082E2LogK = q11EdgeS000G028082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082E2LogArgument q11EdgeS000G028082E2LogK q11EdgeS000G028082E2LogDown q11EdgeS000G028082E2LogUp q11EdgeS000G028082E2LogY q11EdgeS000G028082E2LogH0 q11EdgeS000G028082E2LogP6 q11EdgeS000G028082E2LogPositive
    q11EdgeS000G028082E2LogDown_exact q11EdgeS000G028082E2LogUp_exact q11EdgeS000G028082E2LogY_exact q11EdgeS000G028082E2LogH0_exact q11EdgeS000G028082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E2LogDown = N3.frac (366519685595) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G028082E2LogUp = N3.frac (733039371191) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082E2LogY = N3.frac (-183236128293) (916275499483) := rfl
  have hBridge7 : q11EdgeS000G028082E2LogH0 = N3.frac (162784752485340217580742194134101720201589238631489324926498645726897171657245749973399780166842960992579723876473171187628) (160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865) := rfl
  have hBridge8 : q11EdgeS000G028082E2LogP6 = N3.frac (1432627491291315914309616781518810933821944877363130603366072592357862267831450568583345415037017119393985374029411270626215793098024401) (350197376424646789304281208746550218905919892218626872880423067473772699541987807642625231294511715870411214725514019385327567808375824793527761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (366519685595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366519685594 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (916275499483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916275499482 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-183236128293 : Int) * 1 < (0 : Int) * 916275499483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183236128292 rfl
  have hBridge16 : q11EdgeS000G028082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G028082E2LogY) = N3.frac (183236128293) (916275499483) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-183236128293) (916275499483))
  have hInt18 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-183236128293 : Int) * (162784752485340217580742194134101720201589238631489324926498645726897171657245749973399780166842960992579723876473171187628 : Int) * (147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795 : Int) = (-29828047790548050710377410770514574849170395552367769691891868643704486386605925665154883456029633745220332905259953280108755382359004 : Int) * 916275499483 * 160591098794018740604348806137073915672811791060995128367293141260319543339694525611553181112192936781680818257493264647865 := rfl
  have hBridge22 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogH0) = N3.frac (-29828047790548050710377410770514574849170395552367769691891868643704486386605925665154883456029633745220332905259953280108755382359004) (147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29828047790548050710377410770514574849170395552367769691891868643704486386605925665154883456029633745220332905259953280108755382359004 : Int) * (147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795 : Int) = (-59656095581096101420754821541029149698340791104735539383783737287408972773211851330309766912059267490440665810519906560217510764718008 : Int) * 1 * 147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogH0)) = N3.frac (-59656095581096101420754821541029149698340791104735539383783737287408972773211851330309766912059267490440665810519906560217510764718008) (147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (350197376424646789304281208746550218905919892218626872880423067473772699541987807642625231294511715870411214725514019385327567808375824793527761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (320877276001129405581632526614536290181164739028207862984915993081886091275244163778442558565757125135756413873225122856209961835189110493671744555901647563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183236128293 : Int) * (1432627491291315914309616781518810933821944877363130603366072592357862267831450568583345415037017119393985374029411270626215793098024401 : Int) * (320877276001129405581632526614536290181164739028207862984915993081886091275244163778442558565757125135756413873225122856209961835189110493671744555901647563 : Int) = (262509114790334303111229535102046591662609024367284750786500175176836341875587603285225675732856200233313602408218793939725419513212343066480477493 : Int) * 916275499483 * 350197376424646789304281208746550218905919892218626872880423067473772699541987807642625231294511715870411214725514019385327567808375824793527761 := rfl
  have hBridge32 : ((-q11EdgeS000G028082E2LogY) * q11EdgeS000G028082E2LogP6) = N3.frac (262509114790334303111229535102046591662609024367284750786500175176836341875587603285225675732856200233313602408218793939725419513212343066480477493) (320877276001129405581632526614536290181164739028207862984915993081886091275244163778442558565757125135756413873225122856209961835189110493671744555901647563) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (916275499483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-183236128293 : Int) * (-183236128293 : Int) * (839560790952821133267289 : Int) = (33575478711808755093849 : Int) * 916275499483 * 916275499483 := rfl
  have hBridge37 : (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) = N3.frac (33575478711808755093849) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G028082E2LogY ^ 2) = (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogY) := pow_two q11EdgeS000G028082E2LogY
  have hBridge39 : (q11EdgeS000G028082E2LogY ^ 2) = N3.frac (33575478711808755093849) (839560790952821133267289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 839560790952821133267289 - (33575478711808755093849 : Int) * 1) * (839560790952821133267289 : Int) = (805985312241012378173440 : Int) * 1 * 839560790952821133267289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G028082E2LogY ^ 2)) = N3.frac (805985312241012378173440) (839560790952821133267289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (320877276001129405581632526614536290181164739028207862984915993081886091275244163778442558565757125135756413873225122856209961835189110493671744555901647563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (839560790952821133267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (308044842345846279838558788389781042430718645553063323824770571494343398345034681117377187382158795683909521692909930134900031713570109321954667304300052480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (805985312241012378173440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (262509114790334303111229535102046591662609024367284750786500175176836341875587603285225675732856200233313602408218793939725419513212343066480477493 : Int) * 839560790952821133267289 * (308044842345846279838558788389781042430718645553063323824770571494343398345034681117377187382158795683909521692909930134900031713570109321954667304300052480 : Int) = (262509114790334303111229535102046591662609024367284750786500175176836341875587603285225675732856200233313602408218793939725419513212343066480477493 : Int) * 320877276001129405581632526614536290181164739028207862984915993081886091275244163778442558565757125135756413873225122856209961835189110493671744555901647563 * (805985312241012378173440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G028082E2LogY) * q11EdgeS000G028082E2LogP6) / ((1 : Rat) - (q11EdgeS000G028082E2LogY ^ 2))) = N3.frac (262509114790334303111229535102046591662609024367284750786500175176836341875587603285225675732856200233313602408218793939725419513212343066480477493) (308044842345846279838558788389781042430718645553063323824770571494343398345034681117377187382158795683909521692909930134900031713570109321954667304300052480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (308044842345846279838558788389781042430718645553063323824770571494343398345034681117377187382158795683909521692909930134900031713570109321954667304300052480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (154022421172923139919279394194890521215359322776531661912385285747171699172517340558688593691079397841954760846454965067450015856785054660977333652150026240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (262509114790334303111229535102046591662609024367284750786500175176836341875587603285225675732856200233313602408218793939725419513212343066480477493 : Int) * (154022421172923139919279394194890521215359322776531661912385285747171699172517340558688593691079397841954760846454965067450015856785054660977333652150026240 : Int) = (262509114790334303111229535102046591662609024367284750786500175176836341875587603285225675732856200233313602408218793939725419513212343066480477493 : Int) * 1 * 308044842345846279838558788389781042430718645553063323824770571494343398345034681117377187382158795683909521692909930134900031713570109321954667304300052480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G028082E2LogY) * q11EdgeS000G028082E2LogP6) / ((1 : Rat) - (q11EdgeS000G028082E2LogY ^ 2)))) = N3.frac (262509114790334303111229535102046591662609024367284750786500175176836341875587603285225675732856200233313602408218793939725419513212343066480477493) (154022421172923139919279394194890521215359322776531661912385285747171699172517340558688593691079397841954760846454965067450015856785054660977333652150026240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS000G028082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS000G028082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS000G028082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS000G028082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733039371191 : Int) * 549755813888 - (366519685595 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G028082E2LogUp - q11EdgeS000G028082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733039371190 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (366519685595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (733039371190 : Int) = (1 : Int) * 1099511627776 * (366519685595 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G028082E2LogUp - q11EdgeS000G028082E2LogDown) / q11EdgeS000G028082E2LogDown) = N3.frac (1) (733039371190) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (154022421172923139919279394194890521215359322776531661912385285747171699172517340558688593691079397841954760846454965067450015856785054660977333652150026240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1694246632902154539112073336143795733368952550541848281036238143218888690897690746145574530601873376261502369311004615741950174424635601270750670173650288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-59656095581096101420754821541029149698340791104735539383783737287408972773211851330309766912059267490440665810519906560217510764718008 : Int) * 154022421172923139919279394194890521215359322776531661912385285747171699172517340558688593691079397841954760846454965067450015856785054660977333652150026240 - (262509114790334303111229535102046591662609024367284750786500175176836341875587603285225675732856200233313602408218793939725419513212343066480477493 : Int) * 147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795) * (1694246632902154539112073336143795733368952550541848281036238143218888690897690746145574530601873376261502369311004615741950174424635601270750670173650288640 : Int) = (-686884814659163406609859256834686399632465145218246279896718108013245637006711426607100604222477421141479973406683573055927967282079576507448726224652613959 : Int) * 147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795 * 154022421172923139919279394194890521215359322776531661912385285747171699172517340558688593691079397841954760846454965067450015856785054660977333652150026240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082E2LogY) * q11EdgeS000G028082E2LogP6) / ((1 : Rat) - (q11EdgeS000G028082E2LogY ^ 2))))) = N3.frac (-686884814659163406609859256834686399632465145218246279896718108013245637006711426607100604222477421141479973406683573055927967282079576507448726224652613959) (1694246632902154539112073336143795733368952550541848281036238143218888690897690746145574530601873376261502369311004615741950174424635601270750670173650288640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G028082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1694246632902154539112073336143795733368952550541848281036238143218888690897690746145574530601873376261502369311004615741950174424635601270750670173650288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (161575949945655301963050206770305226647277121595558956245063604661835545625466417898709729252040231348180996829128705572314279024566230895114008920064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-686884814659163406609859256834686399632465145218246279896718108013245637006711426607100604222477421141479973406683573055927967282079576507448726224652613959 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1694246632902154539112073336143795733368952550541848281036238143218888690897690746145574530601873376261502369311004615741950174424635601270750670173650288640) * (161575949945655301963050206770305226647277121595558956245063604661835545625466417898709729252040231348180996829128705572314279024566230895114008920064000000000000000000000 : Int) = (-289498268909242781277745160682787012879085380064636060982549766553817639562304715925838387014371865358872488783986369926809490542990982411020518970823492595675947163209879 : Int) * 1694246632902154539112073336143795733368952550541848281036238143218888690897690746145574530601873376261502369311004615741950174424635601270750670173650288640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082E2LogY) * q11EdgeS000G028082E2LogP6) / ((1 : Rat) - (q11EdgeS000G028082E2LogY ^ 2))))) + ((q11EdgeS000G028082E2LogK : Rat) * L2.hi)) = N3.frac (-289498268909242781277745160682787012879085380064636060982549766553817639562304715925838387014371865358872488783986369926809490542990982411020518970823492595675947163209879) (161575949945655301963050206770305226647277121595558956245063604661835545625466417898709729252040231348180996829128705572314279024566230895114008920064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (154022421172923139919279394194890521215359322776531661912385285747171699172517340558688593691079397841954760846454965067450015856785054660977333652150026240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1694246632902154539112073336143795733368952550541848281036238143218888690897690746145574530601873376261502369311004615741950174424635601270750670173650288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-59656095581096101420754821541029149698340791104735539383783737287408972773211851330309766912059267490440665810519906560217510764718008 : Int) * 154022421172923139919279394194890521215359322776531661912385285747171699172517340558688593691079397841954760846454965067450015856785054660977333652150026240 + (262509114790334303111229535102046591662609024367284750786500175176836341875587603285225675732856200233313602408218793939725419513212343066480477493 : Int) * 147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795) * (1694246632902154539112073336143795733368952550541848281036238143218888690897690746145574530601873376261502369311004615741950174424635601270750670173650288640 : Int) = (-686884808883962881222504588387636627387440128640847743816453590710241783116311905344173331947512555018643568273784320075114500608120347216777178762082109113 : Int) * 147145689260013320480112315625202137847196245857465145763771225288979365701765067395366627058992144611099234273164786772730808984553795 * 154022421172923139919279394194890521215359322776531661912385285747171699172517340558688593691079397841954760846454965067450015856785054660977333652150026240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082E2LogY) * q11EdgeS000G028082E2LogP6) / ((1 : Rat) - (q11EdgeS000G028082E2LogY ^ 2))))) = N3.frac (-686884808883962881222504588387636627387440128640847743816453590710241783116311905344173331947512555018643568273784320075114500608120347216777178762082109113) (1694246632902154539112073336143795733368952550541848281036238143218888690897690746145574530601873376261502369311004615741950174424635601270750670173650288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1694246632902154539112073336143795733368952550541848281036238143218888690897690746145574530601873376261502369311004615741950174424635601270750670173650288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733039371190 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (242035233271736362730296190877685104766993221505978325862319734745555527271098678020796361514553339465928909901572087963135739203519371610107238596235755520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-686884808883962881222504588387636627387440128640847743816453590710241783116311905344173331947512555018643568273784320075114500608120347216777178762082109113 : Int) * 733039371190 + (1 : Int) * 1694246632902154539112073336143795733368952550541848281036238143218888690897690746145574530601873376261502369311004615741950174424635601270750670173650288640) * (242035233271736362730296190877685104766993221505978325862319734745555527271098678020796361514553339465928909901572087963135739203519371610107238596235755520 : Int) = (-98126401268807374059707800939236801769658037394175379972472027653912276749909954399419815392893193768626756323807256121848286652303785917590062131763794751 : Int) * 1694246632902154539112073336143795733368952550541848281036238143218888690897690746145574530601873376261502369311004615741950174424635601270750670173650288640 * 733039371190 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082E2LogY) * q11EdgeS000G028082E2LogP6) / ((1 : Rat) - (q11EdgeS000G028082E2LogY ^ 2))))) + ((q11EdgeS000G028082E2LogUp - q11EdgeS000G028082E2LogDown) / q11EdgeS000G028082E2LogDown)) = N3.frac (-98126401268807374059707800939236801769658037394175379972472027653912276749909954399419815392893193768626756323807256121848286652303785917590062131763794751) (242035233271736362730296190877685104766993221505978325862319734745555527271098678020796361514553339465928909901572087963135739203519371610107238596235755520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G028082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (242035233271736362730296190877685104766993221505978325862319734745555527271098678020796361514553339465928909901572087963135739203519371610107238596235755520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23082278563665043137578600967186460949611017370794136606437657808833649375066631128387104178862890192597285261304100796044897003509461556444858417152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-98126401268807374059707800939236801769658037394175379972472027653912276749909954399419815392893193768626756323807256121848286652303785917590062131763794751 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 242035233271736362730296190877685104766993221505978325862319734745555527271098678020796361514553339465928909901572087963135739203519371610107238596235755520) * (23082278563665043137578600967186460949611017370794136606437657808833649375066631128387104178862890192597285261304100796044897003509461556444858417152000000000000000000000 : Int) = (-41356895479750902966303633997172051182391511164191818390604144785777711267436137553200305545885896473640264235773582340897545379931559418410986837010340333877202693200143 : Int) * 242035233271736362730296190877685104766993221505978325862319734745555527271098678020796361514553339465928909901572087963135739203519371610107238596235755520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082E2LogY) * q11EdgeS000G028082E2LogP6) / ((1 : Rat) - (q11EdgeS000G028082E2LogY ^ 2))))) + ((q11EdgeS000G028082E2LogUp - q11EdgeS000G028082E2LogDown) / q11EdgeS000G028082E2LogDown)) + ((q11EdgeS000G028082E2LogK : Rat) * L2.lo)) = N3.frac (-41356895479750902966303633997172051182391511164191818390604144785777711267436137553200305545885896473640264235773582340897545379931559418410986837010340333877202693200143) (23082278563665043137578600967186460949611017370794136606437657808833649375066631128387104178862890192597285261304100796044897003509461556444858417152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (161575949945655301963050206770305226647277121595558956245063604661835545625466417898709729252040231348180996829128705572314279024566230895114008920064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1970012944339 : Int) * 161575949945655301963050206770305226647277121595558956245063604661835545625466417898709729252040231348180996829128705572314279024566230895114008920064000000000000000000000 ≤ (-289498268909242781277745160682787012879085380064636060982549766553817639562304715925838387014371865358872488783986369926809490542990982411020518970823492595675947163209879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75586006743545639613927306127281230788405434847327699674494879621954887064727389239021994201376488334707704075091974268416259564700306754763737264551915568536399586000896 rfl
  have hInt115 : (-289498268909242781277745160682787012879085380064636060982549766553817639562304715925838387014371865358872488783986369926809490542990982411020518970823492595675947163209879 : Int) * 1099511627776 < ((-1970012944339 : Int)+1) * 161575949945655301963050206770305226647277121595558956245063604661835545625466417898709729252040231348180996829128705572314279024566230895114008920064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85989943202109662349122900643023995858871686748231256570568725039880658560739028659687735050663743013473292754036731303898019459865924140350271655512084431463600413999103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082E2LogY) * q11EdgeS000G028082E2LogP6) / ((1 : Rat) - (q11EdgeS000G028082E2LogY ^ 2))))) + ((q11EdgeS000G028082E2LogK : Rat) * L2.hi))) = N3.frac (-1970012944339) 1099511627776 := root129_rdn_cert (-1970012944339 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23082278563665043137578600967186460949611017370794136606437657808833649375066631128387104178862890192597285261304100796044897003509461556444858417152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1970012940589 : Int)-1) * 23082278563665043137578600967186460949611017370794136606437657808833649375066631128387104178862890192597285261304100796044897003509461556444858417152000000000000000000000 < (-41356895479750902966303633997172051182391511164191818390604144785777711267436137553200305545885896473640264235773582340897545379931559418410986837010340333877202693200143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20481391764084129530442657894328238634704397423877967029719553757586153173199178298797339051624181142589977223138730015976651088365796036075511154609549502019643514028031 rfl
  have hInt119 : (-41356895479750902966303633997172051182391511164191818390604144785777711267436137553200305545885896473640264235773582340897545379931559418410986837010340333877202693200143 : Int) * 1099511627776 ≤ (-1970012940589 : Int) * 23082278563665043137578600967186460949611017370794136606437657808833649375066631128387104178862890192597285261304100796044897003509461556444858417152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2600886799580913607135943072858222314906619946916169576718104051247496201867452829589765127238709050007308038165370780068245915143665520369347262542450497980356485971968 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082E2LogY) * q11EdgeS000G028082E2LogP6) / ((1 : Rat) - (q11EdgeS000G028082E2LogY ^ 2))))) + ((q11EdgeS000G028082E2LogUp - q11EdgeS000G028082E2LogDown) / q11EdgeS000G028082E2LogDown)) + ((q11EdgeS000G028082E2LogK : Rat) * L2.lo))) = N3.frac (-1970012940589) 1099511627776 := root129_rup_cert (-1970012940589 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G028082E2LogPositive.lo = N3.frac (-1970012944339) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G028082E2LogPositive.hi = N3.frac (-1970012940589) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1970012944339 : Int) * 1099511627776 = (-1970012944339 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082E2LogY) * q11EdgeS000G028082E2LogP6) / ((1 : Rat) - (q11EdgeS000G028082E2LogY ^ 2))))) + ((q11EdgeS000G028082E2LogK : Rat) * L2.hi))) = q11EdgeS000G028082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1970012940589 : Int) * 1099511627776 = (-1970012940589 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G028082E2LogY * q11EdgeS000G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082E2LogY) * q11EdgeS000G028082E2LogP6) / ((1 : Rat) - (q11EdgeS000G028082E2LogY ^ 2))))) + ((q11EdgeS000G028082E2LogUp - q11EdgeS000G028082E2LogDown) / q11EdgeS000G028082E2LogDown)) + ((q11EdgeS000G028082E2LogK : Rat) * L2.lo))) = q11EdgeS000G028082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G028082E2LogValue : QI := ⟨((-1970012944339 : Rat) / 1099511627776), ((-1970012940589 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082E2LogValue_exact : logI q11EdgeS000G028082E2LogArgument = q11EdgeS000G028082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082E2LogArgument q11EdgeS000G028082E2LogK q11EdgeS000G028082E2LogPositive q11EdgeS000G028082E2LogValue q11EdgeS000G028082E2LogK_exact q11EdgeS000G028082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E2LogArgument = N3.frac (4170830675964958325358250244276705262003761) (25023904613816217267225568754164494025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt7 : (0 : Int) * 25023904613816217267225568754164494025000000 < (4170830675964958325358250244276705262003761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4170830675964958325358250244276705262003760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082E2LogPositive.lo = N3.frac (-1970012944339) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G028082E2LogPositive.hi = N3.frac (-1970012940589) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G028082E2LogValue.lo = N3.frac (-1970012944339) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G028082E2LogValue.hi = N3.frac (-1970012940589) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1970012944339 : Int) * 1099511627776 = (-1970012944339 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G028082E2LogPositive.lo = q11EdgeS000G028082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1970012940589 : Int) * 1099511627776 = (-1970012940589 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G028082E2LogPositive.hi = q11EdgeS000G028082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082E2AtanMagnitude : Rat := ((2026861258040154360569 : Rat) / 250328018050000000000)
def q11EdgeS000G028082E2AtanReduced : Rat := ((250328018050000000000 : Rat) / 2026861258040154360569)
def q11EdgeS000G028082E2AtanRatio : Rat := ((250328018050000000000 : Rat) / 2026861258040154360569)
def q11EdgeS000G028082E2AtanDown : Rat := ((135795464791 : Rat) / 1099511627776)
def q11EdgeS000G028082E2AtanUp : Rat := ((16974433099 : Rat) / 137438953472)
def q11EdgeS000G028082E2AtanIndex : Nat := 0
theorem q11EdgeS000G028082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082E2AtanArgument = q11EdgeS000G028082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082E2AtanArgument = N3.frac (2026861258040154360569) (250328018050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (0 : Int) * 250328018050000000000 ≤ (2026861258040154360569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2026861258040154360569 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082E2AtanMagnitude = N3.frac (2026861258040154360569) (250328018050000000000) := rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2026861258040154360569 : Int) * 250328018050000000000 = (2026861258040154360569 : Int) * 250328018050000000000 := rfl
  have hBridge11 : q11EdgeS000G028082E2AtanArgument = q11EdgeS000G028082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082E2AtanMagnitude = q11EdgeS000G028082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G028082E2AtanMagnitude = N3.frac (2026861258040154360569) (250328018050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (1 : Int) * 250328018050000000000 < (2026861258040154360569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1776533239990154360568 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2026861258040154360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2026861258040154360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 250328018050000000000 * (2026861258040154360569 : Int) = (250328018050000000000 : Int) * 1 * (2026861258040154360569 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082E2AtanMagnitude) = N3.frac (250328018050000000000) (2026861258040154360569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082E2AtanReduced = N3.frac (250328018050000000000) (2026861258040154360569) := rfl
  have hInt14 : (2026861258040154360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2026861258040154360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250328018050000000000 : Int) * 2026861258040154360569 = (250328018050000000000 : Int) * 2026861258040154360569 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082E2AtanMagnitude) = q11EdgeS000G028082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082E2AtanIndex_exact : atIdx q11EdgeS000G028082E2AtanReduced = q11EdgeS000G028082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G028082E2AtanReduced = N3.frac (250328018050000000000) (2026861258040154360569) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2026861258040154360569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2026861258040154360568 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (250328018050000000000 : Int) * 8 < (1 : Int) * 2026861258040154360569 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24237113640154360568 rfl
  have hBridge13 : q11EdgeS000G028082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082E2AtanIndex]
theorem q11EdgeS000G028082E2AtanRatio_exact : (q11EdgeS000G028082E2AtanReduced - (q11EdgeS000G028082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082E2AtanReduced * ((q11EdgeS000G028082E2AtanIndex : Rat) / 4)) = q11EdgeS000G028082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G028082E2AtanReduced = N3.frac (250328018050000000000) (2026861258040154360569) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2026861258040154360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2026861258040154360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((250328018050000000000 : Int) * 1 - (0 : Int) * 2026861258040154360569) * (2026861258040154360569 : Int) = (250328018050000000000 : Int) * 2026861258040154360569 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082E2AtanReduced - ((q11EdgeS000G028082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (250328018050000000000) (2026861258040154360569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2026861258040154360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250328018050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2026861258040154360569 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082E2AtanReduced * ((q11EdgeS000G028082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082E2AtanReduced * ((q11EdgeS000G028082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2026861258040154360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2026861258040154360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (250328018050000000000 : Int) * 1 * (2026861258040154360569 : Int) = (250328018050000000000 : Int) * 2026861258040154360569 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082E2AtanReduced - ((q11EdgeS000G028082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082E2AtanReduced * ((q11EdgeS000G028082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (250328018050000000000) (2026861258040154360569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082E2AtanRatio = N3.frac (250328018050000000000) (2026861258040154360569) := rfl
  have hInt35 : (2026861258040154360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2026861258040154360569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (250328018050000000000 : Int) * 2026861258040154360569 = (250328018050000000000 : Int) * 2026861258040154360569 := rfl
  have hBridge38 : ((q11EdgeS000G028082E2AtanReduced - ((q11EdgeS000G028082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082E2AtanReduced * ((q11EdgeS000G028082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082E2AtanDown_exact : rdn q11EdgeS000G028082E2AtanRatio = q11EdgeS000G028082E2AtanDown := by
  have hBridge1 : q11EdgeS000G028082E2AtanRatio = N3.frac (250328018050000000000) (2026861258040154360569) := rfl
  have hInt2 : 0 < (2026861258040154360569 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (135795464791 : Int) * 2026861258040154360569 ≤ (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1661662221947241773921 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 < ((135795464791 : Int)+1) * 2026861258040154360569 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365199036092912586647 rfl
  have hBridge5 : (rdn q11EdgeS000G028082E2AtanRatio) = N3.frac (135795464791) 1099511627776 := root129_rdn_cert (135795464791 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135795464791 : Int) * 1099511627776 = (135795464791 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082E2AtanRatio) = q11EdgeS000G028082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082E2AtanUp_exact : rup q11EdgeS000G028082E2AtanRatio = q11EdgeS000G028082E2AtanUp := by
  have hBridge1 : q11EdgeS000G028082E2AtanRatio = N3.frac (250328018050000000000) (2026861258040154360569) := rfl
  have hInt2 : 0 < (2026861258040154360569 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((135795464792 : Int)-1) * 2026861258040154360569 < (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1661662221947241773920 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 ≤ (135795464792 : Int) * 2026861258040154360569 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365199036092912586648 rfl
  have hBridge5 : (rup q11EdgeS000G028082E2AtanRatio) = N3.frac (135795464792) 1099511627776 := root129_rup_cert (135795464792 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082E2AtanUp = N3.frac (16974433099) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135795464792 : Int) * 137438953472 = (16974433099 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082E2AtanRatio) = q11EdgeS000G028082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082E2AtanH0 : Rat := ((1271773431723500518772337779230940084492669307522425645034826440378591965536391354538003185084959444042882777270733138007619 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G028082E2AtanH1 : Rat := ((349247036154625632601194889772781788543745103480992140695936493849513743275315843507127828959930221 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G028082E2AtanH2 : Rat := ((173034388811550251701029489194522979396771898096234082329339890120291798499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G028082E2AtanH3 : Rat := ((142993517564766182960250658593554780213951691162655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G028082E2AtanH4 : Rat := ((13132220341440687435704807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G028082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082E2AtanP1 : Rat := ((18440408257803720673681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G028082E2AtanP2 : Rat := ((340048656714475652744183396889336240486089761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G028082E2AtanP3 : Rat := ((6270636057332679453748181696408651420411139645395964466620356280241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G028082E2AtanP4 : Rat := ((115633088933319307431240010223693678572750712589629333894539230845548792936760535749037121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G028082E2AtanP5 : Rat := ((2132321368041333383309862123733885897993844626491106898610080896026485410989690313377577358109898695837196712401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G028082E2AtanP6 : Rat := ((39320876563520730805303499506321222571720176338625287039793671834231040843796638767220147132759408304929553751745589747046450127018081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G028082E2AtanH6_exact : hsum (-q11EdgeS000G028082E2AtanDown ^ 2) 6 0 = q11EdgeS000G028082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge8 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (-18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082E2AtanH5_exact : hsum (-q11EdgeS000G028082E2AtanDown ^ 2) 5 1 = q11EdgeS000G028082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge8 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (-18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18440408257803720673681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH6)) = q11EdgeS000G028082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082E2AtanDown ^ 2) 5 0 q11EdgeS000G028082E2AtanH6 q11EdgeS000G028082E2AtanH5 q11EdgeS000G028082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5530aadb7629e0f9 : q11EdgeS000G028082E2AtanH4 = N3.frac (13132220341440687435704807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanH4_exact : hsum (-q11EdgeS000G028082E2AtanDown ^ 2) 4 2 = q11EdgeS000G028082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge8 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (-18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E2AtanH4 = N3.frac (13132220341440687435704807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5530aadb7629e0f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18440408257803720673681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18440408257803720673681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH5) = N3.frac (-18440408257803720673681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18440408257803720673681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13132220341440687435704807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH5)) = N3.frac (13132220341440687435704807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13132220341440687435704807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13132220341440687435704807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH5)) = q11EdgeS000G028082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082E2AtanDown ^ 2) 4 1 q11EdgeS000G028082E2AtanH5 q11EdgeS000G028082E2AtanH4 q11EdgeS000G028082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_91aa623a3dfd3fab : q11EdgeS000G028082E2AtanH3 = N3.frac (142993517564766182960250658593554780213951691162655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanH3_exact : hsum (-q11EdgeS000G028082E2AtanDown ^ 2) 3 3 = q11EdgeS000G028082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge8 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (-18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E2AtanH3 = N3.frac (142993517564766182960250658593554780213951691162655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91aa623a3dfd3fab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082E2AtanH4 = N3.frac (13132220341440687435704807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5530aadb7629e0f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18440408257803720673681 : Int) * (13132220341440687435704807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-242163504427600848844877120765319818855090084567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH4) = N3.frac (-242163504427600848844877120765319818855090084567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-242163504427600848844877120765319818855090084567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142993517564766182960250658593554780213951691162655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH4)) = N3.frac (142993517564766182960250658593554780213951691162655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142993517564766182960250658593554780213951691162655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142993517564766182960250658593554780213951691162655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH4)) = q11EdgeS000G028082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082E2AtanDown ^ 2) 3 2 q11EdgeS000G028082E2AtanH4 q11EdgeS000G028082E2AtanH3 q11EdgeS000G028082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_11db0288beebdeef : q11EdgeS000G028082E2AtanH2 = N3.frac (173034388811550251701029489194522979396771898096234082329339890120291798499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanH2_exact : hsum (-q11EdgeS000G028082E2AtanDown ^ 2) 2 4 = q11EdgeS000G028082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge8 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (-18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E2AtanH2 = N3.frac (173034388811550251701029489194522979396771898096234082329339890120291798499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_11db0288beebdeef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082E2AtanH3 = N3.frac (142993517564766182960250658593554780213951691162655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91aa623a3dfd3fab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18440408257803720673681 : Int) * (142993517564766182960250658593554780213951691162655 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-376694120301959385543392675805190734029801538890438904939824761535511865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH3) = N3.frac (-376694120301959385543392675805190734029801538890438904939824761535511865) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-376694120301959385543392675805190734029801538890438904939824761535511865 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173034388811550251701029489194522979396771898096234082329339890120291798499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH3)) = N3.frac (173034388811550251701029489194522979396771898096234082329339890120291798499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173034388811550251701029489194522979396771898096234082329339890120291798499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173034388811550251701029489194522979396771898096234082329339890120291798499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH3)) = q11EdgeS000G028082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082E2AtanDown ^ 2) 2 3 q11EdgeS000G028082E2AtanH3 q11EdgeS000G028082E2AtanH2 q11EdgeS000G028082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_63357094f7df5f6e : q11EdgeS000G028082E2AtanH1 = N3.frac (349247036154625632601194889772781788543745103480992140695936493849513743275315843507127828959930221) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanH1_exact : hsum (-q11EdgeS000G028082E2AtanDown ^ 2) 1 5 = q11EdgeS000G028082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge8 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (-18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E2AtanH1 = N3.frac (349247036154625632601194889772781788543745103480992140695936493849513743275315843507127828959930221) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63357094f7df5f6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082E2AtanH2 = N3.frac (173034388811550251701029489194522979396771898096234082329339890120291798499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_11db0288beebdeef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-18440408257803720673681 : Int) * (173034388811550251701029489194522979396771898096234082329339890120291798499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-3190824772324530993983691745194310365701142707855566345325371441152511478489847246660915384604819 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH2) = N3.frac (-3190824772324530993983691745194310365701142707855566345325371441152511478489847246660915384604819) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-3190824772324530993983691745194310365701142707855566345325371441152511478489847246660915384604819 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349247036154625632601194889772781788543745103480992140695936493849513743275315843507127828959930221 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH2)) = N3.frac (349247036154625632601194889772781788543745103480992140695936493849513743275315843507127828959930221) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349247036154625632601194889772781788543745103480992140695936493849513743275315843507127828959930221 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349247036154625632601194889772781788543745103480992140695936493849513743275315843507127828959930221 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH2)) = q11EdgeS000G028082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082E2AtanDown ^ 2) 1 4 q11EdgeS000G028082E2AtanH2 q11EdgeS000G028082E2AtanH1 q11EdgeS000G028082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_58f1fe3381604926 : q11EdgeS000G028082E2AtanH0 = N3.frac (1271773431723500518772337779230940084492669307522425645034826440378591965536391354538003185084959444042882777270733138007619) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanH0_exact : hsum (-q11EdgeS000G028082E2AtanDown ^ 2) 0 6 = q11EdgeS000G028082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge8 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (-18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082E2AtanH0 = N3.frac (1271773431723500518772337779230940084492669307522425645034826440378591965536391354538003185084959444042882777270733138007619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58f1fe3381604926
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082E2AtanH1 = N3.frac (349247036154625632601194889772781788543745103480992140695936493849513743275315843507127828959930221) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63357094f7df5f6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-18440408257803720673681 : Int) * (349247036154625632601194889772781788543745103480992140695936493849513743275315843507127828959930221 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-6440257929519233107342210910550793300535059928039993816349941109028607361945036803671264788708782517889292855776871213501 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH1) = N3.frac (-6440257929519233107342210910550793300535059928039993816349941109028607361945036803671264788708782517889292855776871213501) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-6440257929519233107342210910550793300535059928039993816349941109028607361945036803671264788708782517889292855776871213501 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1271773431723500518772337779230940084492669307522425645034826440378591965536391354538003185084959444042882777270733138007619 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH1)) = N3.frac (1271773431723500518772337779230940084492669307522425645034826440378591965536391354538003185084959444042882777270733138007619) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1271773431723500518772337779230940084492669307522425645034826440378591965536391354538003185084959444042882777270733138007619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1271773431723500518772337779230940084492669307522425645034826440378591965536391354538003185084959444042882777270733138007619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082E2AtanDown ^ 2)) * q11EdgeS000G028082E2AtanH1)) = q11EdgeS000G028082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082E2AtanDown ^ 2) 0 5 q11EdgeS000G028082E2AtanH1 q11EdgeS000G028082E2AtanH0 q11EdgeS000G028082E2AtanH1_exact hBridge33
theorem q11EdgeS000G028082E2AtanP0_exact : (q11EdgeS000G028082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G028082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ad00231fdab620f2 : q11EdgeS000G028082E2AtanP1 = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanP1_exact : (q11EdgeS000G028082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G028082E2AtanP1 = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad00231fdab620f2
  have hBridge2 : q11EdgeS000G028082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge10 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18440408257803720673681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E2AtanP0 * (q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18440408257803720673681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18440408257803720673681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082E2AtanP0 * (q11EdgeS000G028082E2AtanDown ^ 2)) = q11EdgeS000G028082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E2AtanDown ^ 2) 0 q11EdgeS000G028082E2AtanP0 q11EdgeS000G028082E2AtanP1 q11EdgeS000G028082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_803731ffa14e61fe : q11EdgeS000G028082E2AtanP2 = N3.frac (340048656714475652744183396889336240486089761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanP2_exact : (q11EdgeS000G028082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G028082E2AtanP2 = N3.frac (340048656714475652744183396889336240486089761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_803731ffa14e61fe
  have hBridge2 : q11EdgeS000G028082E2AtanP1 = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad00231fdab620f2
  have hBridge3 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge10 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18440408257803720673681 : Int) * (18440408257803720673681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (340048656714475652744183396889336240486089761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E2AtanP1 * (q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (340048656714475652744183396889336240486089761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (340048656714475652744183396889336240486089761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (340048656714475652744183396889336240486089761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082E2AtanP1 * (q11EdgeS000G028082E2AtanDown ^ 2)) = q11EdgeS000G028082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E2AtanDown ^ 2) 1 q11EdgeS000G028082E2AtanP1 q11EdgeS000G028082E2AtanP2 q11EdgeS000G028082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c64beca28a969f01 : q11EdgeS000G028082E2AtanP3 = N3.frac (6270636057332679453748181696408651420411139645395964466620356280241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanP3_exact : (q11EdgeS000G028082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G028082E2AtanP3 = N3.frac (6270636057332679453748181696408651420411139645395964466620356280241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c64beca28a969f01
  have hBridge2 : q11EdgeS000G028082E2AtanP2 = N3.frac (340048656714475652744183396889336240486089761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_803731ffa14e61fe
  have hBridge3 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge10 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (340048656714475652744183396889336240486089761 : Int) * (18440408257803720673681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6270636057332679453748181696408651420411139645395964466620356280241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E2AtanP2 * (q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (6270636057332679453748181696408651420411139645395964466620356280241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6270636057332679453748181696408651420411139645395964466620356280241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6270636057332679453748181696408651420411139645395964466620356280241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082E2AtanP2 * (q11EdgeS000G028082E2AtanDown ^ 2)) = q11EdgeS000G028082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E2AtanDown ^ 2) 2 q11EdgeS000G028082E2AtanP2 q11EdgeS000G028082E2AtanP3 q11EdgeS000G028082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_389bb80300c78ba2 : q11EdgeS000G028082E2AtanP4 = N3.frac (115633088933319307431240010223693678572750712589629333894539230845548792936760535749037121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanP4_exact : (q11EdgeS000G028082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G028082E2AtanP4 = N3.frac (115633088933319307431240010223693678572750712589629333894539230845548792936760535749037121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_389bb80300c78ba2
  have hBridge2 : q11EdgeS000G028082E2AtanP3 = N3.frac (6270636057332679453748181696408651420411139645395964466620356280241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c64beca28a969f01
  have hBridge3 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge10 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6270636057332679453748181696408651420411139645395964466620356280241 : Int) * (18440408257803720673681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (115633088933319307431240010223693678572750712589629333894539230845548792936760535749037121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E2AtanP3 * (q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (115633088933319307431240010223693678572750712589629333894539230845548792936760535749037121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115633088933319307431240010223693678572750712589629333894539230845548792936760535749037121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (115633088933319307431240010223693678572750712589629333894539230845548792936760535749037121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082E2AtanP3 * (q11EdgeS000G028082E2AtanDown ^ 2)) = q11EdgeS000G028082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E2AtanDown ^ 2) 3 q11EdgeS000G028082E2AtanP3 q11EdgeS000G028082E2AtanP4 q11EdgeS000G028082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7fca82fa6c67ebb3 : q11EdgeS000G028082E2AtanP5 = N3.frac (2132321368041333383309862123733885897993844626491106898610080896026485410989690313377577358109898695837196712401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanP5_exact : (q11EdgeS000G028082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G028082E2AtanP5 = N3.frac (2132321368041333383309862123733885897993844626491106898610080896026485410989690313377577358109898695837196712401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7fca82fa6c67ebb3
  have hBridge2 : q11EdgeS000G028082E2AtanP4 = N3.frac (115633088933319307431240010223693678572750712589629333894539230845548792936760535749037121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_389bb80300c78ba2
  have hBridge3 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge10 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115633088933319307431240010223693678572750712589629333894539230845548792936760535749037121 : Int) * (18440408257803720673681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2132321368041333383309862123733885897993844626491106898610080896026485410989690313377577358109898695837196712401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E2AtanP4 * (q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (2132321368041333383309862123733885897993844626491106898610080896026485410989690313377577358109898695837196712401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2132321368041333383309862123733885897993844626491106898610080896026485410989690313377577358109898695837196712401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2132321368041333383309862123733885897993844626491106898610080896026485410989690313377577358109898695837196712401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082E2AtanP4 * (q11EdgeS000G028082E2AtanDown ^ 2)) = q11EdgeS000G028082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E2AtanDown ^ 2) 4 q11EdgeS000G028082E2AtanP4 q11EdgeS000G028082E2AtanP5 q11EdgeS000G028082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_83e6e3fcbc75e371 : q11EdgeS000G028082E2AtanP6 = N3.frac (39320876563520730805303499506321222571720176338625287039793671834231040843796638767220147132759408304929553751745589747046450127018081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanP6_exact : (q11EdgeS000G028082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G028082E2AtanP6 = N3.frac (39320876563520730805303499506321222571720176338625287039793671834231040843796638767220147132759408304929553751745589747046450127018081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_83e6e3fcbc75e371
  have hBridge2 : q11EdgeS000G028082E2AtanP5 = N3.frac (2132321368041333383309862123733885897993844626491106898610080896026485410989690313377577358109898695837196712401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7fca82fa6c67ebb3
  have hBridge3 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135795464791 : Int) * (135795464791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18440408257803720673681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082E2AtanDown ^ 2) = (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanDown) := pow_two q11EdgeS000G028082E2AtanDown
  have hBridge10 : (q11EdgeS000G028082E2AtanDown ^ 2) = N3.frac (18440408257803720673681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2132321368041333383309862123733885897993844626491106898610080896026485410989690313377577358109898695837196712401 : Int) * (18440408257803720673681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39320876563520730805303499506321222571720176338625287039793671834231040843796638767220147132759408304929553751745589747046450127018081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082E2AtanP5 * (q11EdgeS000G028082E2AtanDown ^ 2)) = N3.frac (39320876563520730805303499506321222571720176338625287039793671834231040843796638767220147132759408304929553751745589747046450127018081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39320876563520730805303499506321222571720176338625287039793671834231040843796638767220147132759408304929553751745589747046450127018081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39320876563520730805303499506321222571720176338625287039793671834231040843796638767220147132759408304929553751745589747046450127018081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082E2AtanP5 * (q11EdgeS000G028082E2AtanDown ^ 2)) = q11EdgeS000G028082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082E2AtanDown ^ 2) 5 q11EdgeS000G028082E2AtanP5 q11EdgeS000G028082E2AtanP6 q11EdgeS000G028082E2AtanP5_exact hBridge19
def q11EdgeS000G028082E2AtanSeries : QI := ⟨((2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007 : Rat) / (6435 * 2 ^ 520)), ((2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G028082E2AtanShifted : QI := ⟨((2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007 : Rat) / (6435 * 2 ^ 520)), ((2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G028082E2AtanPositive : QI := ⟨((609984713244948155190463691176659280867258678227892140215608263373814789422654010782939955504458839781617653407848615415817413507264396287168138396685076228027314954295968651 : Rat) / (122737884521484375 * 2 ^ 520)), ((609984713245432138283221189926899821192468053350911768799371085910126761569384394244653003608267383344607815192752508507421869667108878462489503584924836550601640223616138357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G028082E2AtanValue : QI := ⟨((1591997564525 : Rat) / 1099511627776), ((99499847783 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_68b3bfca07765601 : q11EdgeS000G028082E2AtanSeries.lo = N3.frac (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32a4b5f0b705f09d : q11EdgeS000G028082E2AtanSeries.hi = N3.frac (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanSeries_exact : atser q11EdgeS000G028082E2AtanRatio = q11EdgeS000G028082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082E2AtanRatio q11EdgeS000G028082E2AtanDown q11EdgeS000G028082E2AtanUp q11EdgeS000G028082E2AtanH0 q11EdgeS000G028082E2AtanP6 q11EdgeS000G028082E2AtanSeries
    q11EdgeS000G028082E2AtanDown_exact q11EdgeS000G028082E2AtanUp_exact q11EdgeS000G028082E2AtanH0_exact q11EdgeS000G028082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E2AtanDown = N3.frac (135795464791) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082E2AtanUp = N3.frac (16974433099) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G028082E2AtanH0 = N3.frac (1271773431723500518772337779230940084492669307522425645034826440378591965536391354538003185084959444042882777270733138007619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58f1fe3381604926
  have hBridge7 : q11EdgeS000G028082E2AtanP6 = N3.frac (39320876563520730805303499506321222571720176338625287039793671834231040843796638767220147132759408304929553751745589747046450127018081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_83e6e3fcbc75e371
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (135795464791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135795464791 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (135795464791 : Int) * (1271773431723500518772337779230940084492669307522425645034826440378591965536391354538003185084959444042882777270733138007619 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (172701064269737857144219229444314255301554840047267903123242237853226945966152517614362209591650466527188222875008136917070569804242629 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanH0) = N3.frac (172701064269737857144219229444314255301554840047267903123242237853226945966152517614362209591650466527188222875008136917070569804242629) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (135795464791 : Int) * (39320876563520730805303499506321222571720176338625287039793671834231040843796638767220147132759408304929553751745589747046450127018081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5339596708932836475070180443279729461674101678296101459554570179469929695463069390478189134912469833146054208230510187284576814465021296255886071 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanP6) = N3.frac (5339596708932836475070180443279729461674101678296101459554570179469929695463069390478189134912469833146054208230510187284576814465021296255886071) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5339596708932836475070180443279729461674101678296101459554570179469929695463069390478189134912469833146054208230510187284576814465021296255886071 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5339596708932836475070180443279729461674101678296101459554570179469929695463069390478189134912469833146054208230510187284576814465021296255886071 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanP6) / (13 : Rat)) = N3.frac (5339596708932836475070180443279729461674101678296101459554570179469929695463069390478189134912469833146054208230510187284576814465021296255886071) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((172701064269737857144219229444314255301554840047267903123242237853226945966152517614362209591650466527188222875008136917070569804242629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5339596708932836475070180443279729461674101678296101459554570179469929695463069390478189134912469833146054208230510187284576814465021296255886071 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanH0) - ((q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanP6) / (13 : Rat))) = N3.frac (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((172701064269737857144219229444314255301554840047267903123242237853226945966152517614362209591650466527188222875008136917070569804242629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5339596708932836475070180443279729461674101678296101459554570179469929695463069390478189134912469833146054208230510187284576814465021296255886071 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2714176083720593750433698892217636820483287674750116076249781593261255071948622018160837597961435753187873144315494177677283610277581414606678949520857417702297 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanH0) + ((q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanP6) / (13 : Rat))) = N3.frac (2714176083720593750433698892217636820483287674750116076249781593261255071948622018160837597961435753187873144315494177677283610277581414606678949520857417702297) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16974433099 : Int) * 1099511627776 - (135795464791 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G028082E2AtanUp - q11EdgeS000G028082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2714176083720593750433698892217636820483287674750116076249781593261255071948622018160837597961435753187873144315494177677283610277581414606678949520857417702297 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanH0) + ((q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G028082E2AtanUp - q11EdgeS000G028082E2AtanDown)) = N3.frac (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082E2AtanSeries.lo = N3.frac (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68b3bfca07765601
  have hBridge52 : q11EdgeS000G028082E2AtanSeries.hi = N3.frac (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32a4b5f0b705f09d
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanH0) - ((q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanP6) / (13 : Rat))) = q11EdgeS000G028082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanH0) + ((q11EdgeS000G028082E2AtanDown * q11EdgeS000G028082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G028082E2AtanUp - q11EdgeS000G028082E2AtanDown)) = q11EdgeS000G028082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_93459d97408ba395 : q11EdgeS000G028082E2AtanShifted.lo = N3.frac (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3971b6210bbc5af3 : q11EdgeS000G028082E2AtanShifted.hi = N3.frac (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanShifted_exact : atanS q11EdgeS000G028082E2AtanReduced = q11EdgeS000G028082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082E2AtanReduced q11EdgeS000G028082E2AtanRatio q11EdgeS000G028082E2AtanIndex q11EdgeS000G028082E2AtanSeries q11EdgeS000G028082E2AtanShifted
    q11EdgeS000G028082E2AtanIndex_exact q11EdgeS000G028082E2AtanRatio_exact q11EdgeS000G028082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E2AtanSeries.lo = N3.frac (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68b3bfca07765601
  have hBridge5 : q11EdgeS000G028082E2AtanSeries.hi = N3.frac (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32a4b5f0b705f09d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082E2AtanSeries.lo) = N3.frac (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082E2AtanSeries.hi) = N3.frac (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082E2AtanShifted.lo = N3.frac (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93459d97408ba395
  have hBridge17 : q11EdgeS000G028082E2AtanShifted.hi = N3.frac (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3971b6210bbc5af3
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082E2AtanSeries.lo) = q11EdgeS000G028082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082E2AtanSeries.hi) = q11EdgeS000G028082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_77a9fdbc186f281f : q11EdgeS000G028082E2AtanPositive.lo = N3.frac (609984713244948155190463691176659280867258678227892140215608263373814789422654010782939955504458839781617653407848615415817413507264396287168138396685076228027314954295968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f77542c1aa67c58e : q11EdgeS000G028082E2AtanPositive.hi = N3.frac (609984713245432138283221189926899821192468053350911768799371085910126761569384394244653003608267383344607815192752508507421869667108878462489503584924836550601640223616138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082E2AtanPositive_exact : atanP q11EdgeS000G028082E2AtanMagnitude = q11EdgeS000G028082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082E2AtanMagnitude q11EdgeS000G028082E2AtanReduced q11EdgeS000G028082E2AtanShifted q11EdgeS000G028082E2AtanPositive
    q11EdgeS000G028082E2AtanReduced_exact q11EdgeS000G028082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E2AtanMagnitude = N3.frac (2026861258040154360569) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (1 : Int) * 250328018050000000000 < (2026861258040154360569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1776533239990154360568 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082E2AtanShifted.lo = N3.frac (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93459d97408ba395
  have hBridge24 : q11EdgeS000G028082E2AtanShifted.hi = N3.frac (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3971b6210bbc5af3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2714176083740682202354982302226577398657006699927608305297830682617033746983811285300142789726909922961086715149907663979049861895913622330175169636803394984857 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (609984713244948155190463691176659280867258678227892140215608263373814789422654010782939955504458839781617653407848615415817413507264396287168138396685076228027314954295968651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082E2AtanShifted.hi) = N3.frac (609984713244948155190463691176659280867258678227892140215608263373814789422654010782939955504458839781617653407848615415817413507264396287168138396685076228027314954295968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2714176083715307549691855384107317341844440742583058715588268452816296047470946787762329159264862345944309799180679584011135405192169683560358578437564090492007 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (609984713245432138283221189926899821192468053350911768799371085910126761569384394244653003608267383344607815192752508507421869667108878462489503584924836550601640223616138357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082E2AtanShifted.lo) = N3.frac (609984713245432138283221189926899821192468053350911768799371085910126761569384394244653003608267383344607815192752508507421869667108878462489503584924836550601640223616138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082E2AtanPositive.lo = N3.frac (609984713244948155190463691176659280867258678227892140215608263373814789422654010782939955504458839781617653407848615415817413507264396287168138396685076228027314954295968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77a9fdbc186f281f
  have hBridge46 : q11EdgeS000G028082E2AtanPositive.hi = N3.frac (609984713245432138283221189926899821192468053350911768799371085910126761569384394244653003608267383344607815192752508507421869667108878462489503584924836550601640223616138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f77542c1aa67c58e
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (609984713244948155190463691176659280867258678227892140215608263373814789422654010782939955504458839781617653407848615415817413507264396287168138396685076228027314954295968651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (609984713244948155190463691176659280867258678227892140215608263373814789422654010782939955504458839781617653407848615415817413507264396287168138396685076228027314954295968651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082E2AtanShifted.hi) = q11EdgeS000G028082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (609984713245432138283221189926899821192468053350911768799371085910126761569384394244653003608267383344607815192752508507421869667108878462489503584924836550601640223616138357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (609984713245432138283221189926899821192468053350911768799371085910126761569384394244653003608267383344607815192752508507421869667108878462489503584924836550601640223616138357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082E2AtanShifted.lo) = q11EdgeS000G028082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082E2AtanValue_exact : atanI q11EdgeS000G028082E2AtanArgument = q11EdgeS000G028082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082E2AtanArgument q11EdgeS000G028082E2AtanMagnitude q11EdgeS000G028082E2AtanPositive q11EdgeS000G028082E2AtanValue
    q11EdgeS000G028082E2AtanMagnitude_exact q11EdgeS000G028082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E2AtanArgument = N3.frac (2026861258040154360569) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (0 : Int) * 250328018050000000000 ≤ (2026861258040154360569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2026861258040154360569 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082E2AtanPositive.lo = N3.frac (609984713244948155190463691176659280867258678227892140215608263373814789422654010782939955504458839781617653407848615415817413507264396287168138396685076228027314954295968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77a9fdbc186f281f
  have hBridge10 : q11EdgeS000G028082E2AtanPositive.hi = N3.frac (609984713245432138283221189926899821192468053350911768799371085910126761569384394244653003608267383344607815192752508507421869667108878462489503584924836550601640223616138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f77542c1aa67c58e
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1591997564525 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (609984713244948155190463691176659280867258678227892140215608263373814789422654010782939955504458839781617653407848615415817413507264396287168138396685076228027314954295968651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 335378484127310156016357956828209819773084293237689607946583376951265915592016205442874460395449934426232967703423271405596965472765352411131121185555538788587535535676850176 rfl
  have hInt13 : (609984713244948155190463691176659280867258678227892140215608263373814789422654010782939955504458839781617653407848615415817413507264396287168138396685076228027314954295968651 : Int) * 1099511627776 < ((1591997564525 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 85906887108923302654339557153502191117197538088052830459916222122706504005265409770602400486893930599086148543793709733289295444690097674832260315197152411412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G028082E2AtanPositive.lo) = N3.frac (1591997564525) 1099511627776 := root129_rdn_cert (1591997564525 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1591997564528 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (609984713245432138283221189926899821192468053350911768799371085910126761569384394244653003608267383344607815192752508507421869667108878462489503584924836550601640223616138357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24952779788703485982225093381514247519632703118203301146177541611618112582236269053042696629881778368863812078485980973661087237266106271243882621845372003696921888300204031 rfl
  have hInt17 : (609984713245432138283221189926899821192468053350911768799371085910126761569384394244653003608267383344607815192752508507421869667108878462489503584924836550601640223616138357 : Int) * 1099511627776 ≤ (1591997564528 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 396332591447529972688472420600197763370649128207539137260322057462354307015045346160434164252462086656455304168731000165225173680189343814719498878907319196303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G028082E2AtanPositive.hi) = N3.frac (1591997564528) 1099511627776 := root129_rup_cert (1591997564528 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082E2AtanValue.lo = N3.frac (1591997564525) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G028082E2AtanValue.hi = N3.frac (99499847783) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1591997564525 : Int) * 1099511627776 = (1591997564525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082E2AtanPositive.lo) = q11EdgeS000G028082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1591997564528 : Int) * 68719476736 = (99499847783 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082E2AtanPositive.hi) = q11EdgeS000G028082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082E2 : EV := ⟨⟨((-95616981767 : Rat) / 137438953472), ((-764935853375 : Rat) / 1099511627776)⟩, ⟨((-1970012944339 : Rat) / 2199023255552), ((-1970012940589 : Rat) / 2199023255552)⟩, ⟨((1591997564525 : Rat) / 1099511627776), ((99499847783 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G028082E2AtU_exact : edge q11EdgeS000G028082E2U q11EdgeS000G028082Y = q11EdgeS000G028082E2 := by
  refine q11Edge082_exact q11EdgeS000G028082E2U q11EdgeS000G028082Y q11EdgeS000G028082E2LogArgument q11EdgeS000G028082E2AtanArgument q11EdgeS000G028082E2LogValue q11EdgeS000G028082E2AtanValue q11EdgeS000G028082E2
    q11EdgeS000G028082E2LogArgument_exact q11EdgeS000G028082E2AtanArgument_exact q11EdgeS000G028082E2LogValue_exact q11EdgeS000G028082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082E2U = N3.frac (2026861258040154360569) (5002389890224093405000) := rfl
  have hBridge5 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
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
  have hInt17 : 0 < (5002389890224093405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002389890224093404999 rfl
  have hInt18 : (0 : Int) * 5002389890224093405000 ≤ (2026861258040154360569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2026861258040154360569 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082E2LogValue.lo = N3.frac (-1970012944339) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G028082E2LogValue.hi = N3.frac (-1970012940589) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1970012944339 : Int) * (2199023255552 : Int) = (-1970012944339 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.lo) = N3.frac (-1970012944339) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1970012940589 : Int) * (2199023255552 : Int) = (-1970012940589 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.hi) = N3.frac (-1970012940589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082E2AtanValue.lo = N3.frac (1591997564525) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G028082E2AtanValue.hi = N3.frac (99499847783) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1970012944339 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4169036199891 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4169036199891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2026861258040154360569 : Int) * (-4169036199891 : Int) * (11000371701940997778290832834560000 : Int) = (-8450057956926016705673636772497979 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8450057956926016705673636772497979) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (1591997564525 : Int) * (8594040392141404514289713152 : Int) = (622689992293703499494140625 : Int) * 1000477978044818681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082E2AtanValue.lo) = N3.frac (622689992293703499494140625) (8594040392141404514289713152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8450057956926016705673636772497979 : Int) * 8594040392141404514289713152 + (622689992293703499494140625 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (-7653014766790076226321136772497979 : Int) * 11000371701940997778290832834560000 * 8594040392141404514289713152 := rfl
  have hBridge57 : ((q11EdgeS000G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082E2AtanValue.lo)) = N3.frac (-7653014766790076226321136772497979) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1970012940589 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4169036196141 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4169036196141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2026861258040154360569 : Int) * (-4169036196141 : Int) * (11000371701940997778290832834560000 : Int) = (-8450057949325286988023057920364229 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.hi) - (1 : Rat))) = N3.frac (-8450057949325286988023057920364229) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537127524508837782143107072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (99499847783 : Int) * (537127524508837782143107072 : Int) = (38918124518429807004921875 : Int) * 1000477978044818681 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082E2AtanValue.hi) = N3.frac (38918124518429807004921875) (537127524508837782143107072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537127524508837782143107072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8450057949325286988023057920364229 : Int) * 537127524508837782143107072 + (38918124518429807004921875 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (-7653014759187844540562257920364229 : Int) * 11000371701940997778290832834560000 * 537127524508837782143107072 := rfl
  have hBridge77 : ((q11EdgeS000G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082E2AtanValue.hi)) = N3.frac (-7653014759187844540562257920364229) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-764935854136 : Int) * 11000371701940997778290832834560000 ≤ (-7653014766790076226321136772497979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10599406527504103678963699779895296 rfl
  have hInt80 : (-7653014766790076226321136772497979 : Int) * 1099511627776 < ((-764935854136 : Int)+1) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400965174436894099327133054664703 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082E2AtanValue.lo))) = N3.frac (-764935854136) 1099511627776 := root129_rdn_cert (-764935854136 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-764935853375 : Int)-1) * 11000371701940997778290832834560000 < (-7653014759187844540562257920364229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9059048591375196732292618881335295 rfl
  have hInt84 : (-7653014759187844540562257920364229 : Int) * 1099511627776 ≤ (-764935853375 : Int) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1941323110565801045998213953224704 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082E2AtanValue.hi))) = N3.frac (-764935853375) 1099511627776 := root129_rup_cert (-764935853375 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082E2.g.lo = N3.frac (-95616981767) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-764935854136 : Int) * 137438953472 = (-95616981767 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082E2AtanValue.lo))) = q11EdgeS000G028082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082E2.g.hi = N3.frac (-764935853375) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-764935853375 : Int) * 1099511627776 = (-764935853375 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082E2AtanValue.hi))) = q11EdgeS000G028082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082E2.l.lo = N3.frac (-1970012944339) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1970012944339 : Int) * 2199023255552 = (-1970012944339 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.lo) = q11EdgeS000G028082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082E2.l.hi = N3.frac (-1970012940589) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1970012940589 : Int) * 2199023255552 = (-1970012940589 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082E2LogValue.hi) = q11EdgeS000G028082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082E2.a.lo = N3.frac (1591997564525) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1591997564525 : Int) * 1099511627776 = (1591997564525 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G028082E2AtanValue.lo = q11EdgeS000G028082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082E2.a.hi = N3.frac (99499847783) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (99499847783 : Int) * 68719476736 = (99499847783 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G028082E2AtanValue.hi = q11EdgeS000G028082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082E2_exact : edge (q11EdgeS000G028082X - 2) q11EdgeS000G028082Y = q11EdgeS000G028082E2 := by
  rw [q11EdgeS000G028082E2U_exact]
  exact q11EdgeS000G028082E2AtU_exact

end Li2Lean.P0.Q11Data
end
