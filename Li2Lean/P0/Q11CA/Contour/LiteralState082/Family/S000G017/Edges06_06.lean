/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G017.Coordinates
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
def q11EdgeS000G017082P06U : Rat := ((1757740945293801432489 : Rat) / 1250225225792208805000)
def q11EdgeS000G017082P06LogArgument : Rat := ((3091129613983499383133081405942588424735121 : Rat) / 1563063115207179488583807040719528025000000)
def q11EdgeS000G017082P06AtanArgument : Rat := ((1757740945293801432489 : Rat) / 38423732525000000000)
theorem q11EdgeS000G017082P06U_exact : q11EdgeS000G017082X - pinnedEdge 6 = q11EdgeS000G017082P06U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 32 - (32 : Int) * 1250225225792208805000) * (1250225225792208805000 : Int) = (1757740945293801432489 : Int) * 1250225225792208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G017082X - pinnedEdge 6) = N3.frac (1757740945293801432489) (1250225225792208805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082P06U = N3.frac (1757740945293801432489) (1250225225792208805000) := rfl
  have hInt9 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1757740945293801432489 : Int) * 1250225225792208805000 = (1757740945293801432489 : Int) * 1250225225792208805000 := rfl
  have hBridge12 : (q11EdgeS000G017082X - pinnedEdge 6) = q11EdgeS000G017082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082P06LogArgument_exact : q11EdgeS000G017082P06U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082P06LogArgument := by
  have hBridge1 : q11EdgeS000G017082P06U = N3.frac (1757740945293801432489) (1250225225792208805000) := rfl
  have hInt2 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1757740945293801432489 : Int) * (1757740945293801432489 : Int) * (1563063115207179488583807040719528025000000 : Int) = (3089653230762346640257456405942588424735121 : Int) * 1250225225792208805000 * 1250225225792208805000 := rfl
  have hBridge6 : (q11EdgeS000G017082P06U * q11EdgeS000G017082P06U) = N3.frac (3089653230762346640257456405942588424735121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06U ^ 2) = (q11EdgeS000G017082P06U * q11EdgeS000G017082P06U) := pow_two q11EdgeS000G017082P06U
  have hBridge8 : (q11EdgeS000G017082P06U ^ 2) = N3.frac (3089653230762346640257456405942588424735121) (1563063115207179488583807040719528025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt10 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7684746505000000 : Int) * (7684746505000000 : Int) * (62522524608287179543352281628781121 : Int) = (59055328846109715025000000000000 : Int) * 250045045158441761 * 250045045158441761 := rfl
  have hBridge14 : (q11EdgeS000G017082Y * q11EdgeS000G017082Y) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G017082Y ^ 2) = (q11EdgeS000G017082Y * q11EdgeS000G017082Y) := pow_two q11EdgeS000G017082Y
  have hBridge16 : (q11EdgeS000G017082Y ^ 2) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := hBridge15.trans hBridge14
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3089653230762346640257456405942588424735121 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 1563063115207179488583807040719528025000000) * (1563063115207179488583807040719528025000000 : Int) = (3091129613983499383133081405942588424735121 : Int) * 1563063115207179488583807040719528025000000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082P06U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (3091129613983499383133081405942588424735121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082P06LogArgument = N3.frac (3091129613983499383133081405942588424735121) (1563063115207179488583807040719528025000000) := rfl
  have hInt23 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3091129613983499383133081405942588424735121 : Int) * 1563063115207179488583807040719528025000000 = (3091129613983499383133081405942588424735121 : Int) * 1563063115207179488583807040719528025000000 := rfl
  have hBridge26 : ((q11EdgeS000G017082P06U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082P06AtanArgument_exact : q11EdgeS000G017082P06U / q11EdgeS000G017082Y = q11EdgeS000G017082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G017082P06U = N3.frac (1757740945293801432489) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1757740945293801432489 : Int) * 250045045158441761 * (38423732525000000000 : Int) = (1757740945293801432489 : Int) * 1250225225792208805000 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082P06U / q11EdgeS000G017082Y) = N3.frac (1757740945293801432489) (38423732525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082P06AtanArgument = N3.frac (1757740945293801432489) (38423732525000000000) := rfl
  have hInt10 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1757740945293801432489 : Int) * 38423732525000000000 = (1757740945293801432489 : Int) * 38423732525000000000 := rfl
  have hBridge13 : (q11EdgeS000G017082P06U / q11EdgeS000G017082Y) = q11EdgeS000G017082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082P06LogK : Int := 1
def q11EdgeS000G017082P06LogDown : Rat := ((271800681021 : Rat) / 274877906944)
def q11EdgeS000G017082P06LogUp : Rat := ((1087202724085 : Rat) / 1099511627776)
def q11EdgeS000G017082P06LogY : Rat := ((-3077225923 : Rat) / 546678587965)
theorem q11EdgeS000G017082P06LogK_exact : logRed q11EdgeS000G017082P06LogArgument = q11EdgeS000G017082P06LogK := by
  have hBridge1 : q11EdgeS000G017082P06LogArgument = N3.frac (3091129613983499383133081405942588424735121) (1563063115207179488583807040719528025000000) := rfl
  have hInt2 : (1563063115207179488583807040719528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-506447596351033127921809702538296168888719 : Int) * 3091129613983499383133081405942588424735121 + (1001555949840156194836472328548090814817540 : Int) * 1563063115207179488583807040719528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082P06LogArgument.num = (3091129613983499383133081405942588424735121 : Int) ∧ q11EdgeS000G017082P06LogArgument.den = (1563063115207179488583807040719528025000000 : Nat) := N3.canonical hInt2 (-506447596351033127921809702538296168888719) (1001555949840156194836472328548090814817540) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3091129613983499383133081405942588424735121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3091129613983499383133081405942588424735121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3091129613983499383133081405942588424735121 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563063115207179488583807040719528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563063115207179488583807040719528025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563063115207179488583807040719528025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3126126230414358977167614081439056050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3091129613983499383133081405942588424735121 : Int) * 1 * (3126126230414358977167614081439056050000000 : Int) = (3091129613983499383133081405942588424735121 : Int) * 1563063115207179488583807040719528025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082P06LogArgument / pow2z (1 : Int)) = N3.frac (3091129613983499383133081405942588424735121) (3126126230414358977167614081439056050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3126126230414358977167614081439056050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126126230414358977167614081439056049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3091129613983499383133081405942588424735121 : Int) * 3 ≤ (4 : Int) * 3126126230414358977167614081439056050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3231116079706937759271212107928458925794637 rfl
  have hBridge42 : (q11EdgeS000G017082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3126126230414358977167614081439056050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126126230414358977167614081439056049999999 rfl
  have hInt45 : (2 : Int) * 3126126230414358977167614081439056050000000 ≤ (3091129613983499383133081405942588424735121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3021136381121780195064016054949653174205363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G017082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G017082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3091129613983499383133081405942588424735121 : Int) - (Nat.log2 1563063115207179488583807040719528025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G017082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G017082P06LogDown_exact : rdn (q11EdgeS000G017082P06LogArgument / pow2z q11EdgeS000G017082P06LogK) = q11EdgeS000G017082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G017082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P06LogArgument = N3.frac (3091129613983499383133081405942588424735121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3126126230414358977167614081439056050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3091129613983499383133081405942588424735121 : Int) * 1 * (3126126230414358977167614081439056050000000 : Int) = (3091129613983499383133081405942588424735121 : Int) * 1563063115207179488583807040719528025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P06LogArgument / pow2z q11EdgeS000G017082P06LogK) = N3.frac (3091129613983499383133081405942588424735121) (3126126230414358977167614081439056050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3126126230414358977167614081439056050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087202724084 : Int) * 3126126230414358977167614081439056050000000 ≤ (3091129613983499383133081405942588424735121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658606308056227479274878093767644146320896 rfl
  have hInt18 : (3091129613983499383133081405942588424735121 : Int) * 1099511627776 < ((1087202724084 : Int)+1) * 3126126230414358977167614081439056050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2467519922358131497892735987671411903679103 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082P06LogArgument / pow2z q11EdgeS000G017082P06LogK)) = N3.frac (1087202724084) 1099511627776 := root129_rdn_cert (1087202724084 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P06LogDown = N3.frac (271800681021) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087202724084 : Int) * 274877906944 = (271800681021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082P06LogArgument / pow2z q11EdgeS000G017082P06LogK)) = q11EdgeS000G017082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P06LogUp_exact : rup (q11EdgeS000G017082P06LogArgument / pow2z q11EdgeS000G017082P06LogK) = q11EdgeS000G017082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G017082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P06LogArgument = N3.frac (3091129613983499383133081405942588424735121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3126126230414358977167614081439056050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3091129613983499383133081405942588424735121 : Int) * 1 * (3126126230414358977167614081439056050000000 : Int) = (3091129613983499383133081405942588424735121 : Int) * 1563063115207179488583807040719528025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P06LogArgument / pow2z q11EdgeS000G017082P06LogK) = N3.frac (3091129613983499383133081405942588424735121) (3126126230414358977167614081439056050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3126126230414358977167614081439056050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087202724085 : Int)-1) * 3126126230414358977167614081439056050000000 < (3091129613983499383133081405942588424735121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658606308056227479274878093767644146320895 rfl
  have hInt18 : (3091129613983499383133081405942588424735121 : Int) * 1099511627776 ≤ (1087202724085 : Int) * 3126126230414358977167614081439056050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2467519922358131497892735987671411903679104 rfl
  have hBridge19 : (rup (q11EdgeS000G017082P06LogArgument / pow2z q11EdgeS000G017082P06LogK)) = N3.frac (1087202724085) 1099511627776 := root129_rup_cert (1087202724085 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P06LogUp = N3.frac (1087202724085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087202724085 : Int) * 1099511627776 = (1087202724085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082P06LogArgument / pow2z q11EdgeS000G017082P06LogK)) = q11EdgeS000G017082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P06LogY_exact : logCoordinate q11EdgeS000G017082P06LogDown = q11EdgeS000G017082P06LogY := by
  have hBridge1 : q11EdgeS000G017082P06LogDown = N3.frac (271800681021) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((271800681021 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-3077225923 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082P06LogDown - (1 : Rat)) = N3.frac (-3077225923) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((271800681021 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (546678587965 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082P06LogDown + (1 : Rat)) = N3.frac (546678587965) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3077225923 : Int) * 274877906944 * (546678587965 : Int) = (-3077225923 : Int) * 274877906944 * (546678587965 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082P06LogDown - (1 : Rat)) / (q11EdgeS000G017082P06LogDown + (1 : Rat))) = N3.frac (-3077225923) (546678587965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082P06LogDown = ((q11EdgeS000G017082P06LogDown - (1 : Rat)) / (q11EdgeS000G017082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082P06LogDown = N3.frac (-3077225923) (546678587965) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt23 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3077225923 : Int) * 546678587965 = (-3077225923 : Int) * 546678587965 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082P06LogDown = q11EdgeS000G017082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082P06LogH0 : Rat := ((1652184188043407499917002242825603567097831007861571382824272517992819542073643679366597853539197161664160818032060181212 : Rat) / 1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125)
def q11EdgeS000G017082P06LogH1 : Rat := ((1842793825153153727360172556611912966745857121120254067454012876338852549281589684202760716593703 : Rat) / 5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125)
def q11EdgeS000G017082P06LogH2 : Rat := ((3699690917492937932773082565586006966816462263432696756092755546979294432 : Rat) / 18498035926063650022642877975033221216975072491523307655190905044143078125)
def q11EdgeS000G017082P06LogH3 : Rat := ((8842481369285677583058266674956824890466393460383 : Rat) / 61895844187899642456870556999290311416467733933125)
def q11EdgeS000G017082P06LogH4 : Rat := ((3287517487807899320070836 : Rat) / 29586890375401218041281275)
def q11EdgeS000G017082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P06LogP1 : Rat := ((9469319381183201929 : Rat) / 298857478539406242841225)
def q11EdgeS000G017082P06LogP2 : Rat := ((89668009542851818314866134844789321041 : Rat) / 89315792478931662996927210677186596560559500625)
def q11EdgeS000G017082P06LogP3 : Rat := ((849095020636247025497893512382763949875711914834311488089 : Rat) / 26692692534002380985054657972630910847005876611144744091184567163265625)
def q11EdgeS000G017082P06LogP4 : Rat := ((8040351935376964755335659473871996437811299118282056910998047932913765323681 : Rat) / 7977310786139585818270832596969811206343803261232819744052622055422988981634198740949375390625)
def q11EdgeS000G017082P06LogP5 : Rat := ((76136660413198959883053826701694864839829970808024651468324079336489929477762495959412668580649 : Rat) / 2384078987070885212741320290630826048581514245229542588721677610404296212625682149834819722529315271309451594228515625)
def q11EdgeS000G017082P06LogP6 : Rat := ((720962354069268762084959081163943564638559610125143189158815116878555363446693606672800623831288443849281588871921 : Rat) / 712499834714786450959984074565027211111615674457355301565670130679028194431377893848858581454691436822245367429178478002099669874414306640625)
theorem q11EdgeS000G017082P06LogH6_exact : hsum (q11EdgeS000G017082P06LogY ^ 2) 6 0 = q11EdgeS000G017082P06LogH6 := by
  have hBridge1 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt2 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge6 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge8 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082P06LogH5_exact : hsum (q11EdgeS000G017082P06LogY ^ 2) 5 1 = q11EdgeS000G017082P06LogH5 := by
  have hBridge1 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt2 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge6 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge8 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9469319381183201929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 298857478539406242841225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH6)) = q11EdgeS000G017082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P06LogY ^ 2) 5 0 q11EdgeS000G017082P06LogH6 q11EdgeS000G017082P06LogH5 q11EdgeS000G017082P06LogH6_exact hBridge32
theorem q11EdgeS000G017082P06LogH4_exact : hsum (q11EdgeS000G017082P06LogY ^ 2) 4 2 = q11EdgeS000G017082P06LogH4 := by
  have hBridge1 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt2 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge6 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge8 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P06LogH4 = N3.frac (3287517487807899320070836) (29586890375401218041281275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3287432263933468671253475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9469319381183201929 : Int) * (1 : Int) * (3287432263933468671253475 : Int) = (9469319381183201929 : Int) * 298857478539406242841225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH5) = N3.frac (9469319381183201929) (3287432263933468671253475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3287432263933468671253475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29586890375401218041281275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3287432263933468671253475 + (9469319381183201929 : Int) * 9) * (29586890375401218041281275 : Int) = (3287517487807899320070836 : Int) * 9 * 3287432263933468671253475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH5)) = N3.frac (3287517487807899320070836) (29586890375401218041281275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29586890375401218041281275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29586890375401218041281275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3287517487807899320070836 : Int) * 29586890375401218041281275 = (3287517487807899320070836 : Int) * 29586890375401218041281275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH5)) = q11EdgeS000G017082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P06LogY ^ 2) 4 1 q11EdgeS000G017082P06LogH5 q11EdgeS000G017082P06LogH4 q11EdgeS000G017082P06LogH5_exact hBridge32
theorem q11EdgeS000G017082P06LogH3_exact : hsum (q11EdgeS000G017082P06LogY ^ 2) 3 3 = q11EdgeS000G017082P06LogH3 := by
  have hBridge1 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt2 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge6 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge8 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P06LogH3 = N3.frac (8842481369285677583058266674956824890466393460383) (61895844187899642456870556999290311416467733933125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P06LogH4 = N3.frac (3287517487807899320070836) (29586890375401218041281275) := rfl
  have hInt19 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29586890375401218041281275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8842263455414234636695793857041473059495390561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9469319381183201929 : Int) * (3287517487807899320070836 : Int) * (8842263455414234636695793857041473059495390561875 : Int) = (31130553063278051781831130764547281571842644 : Int) * 298857478539406242841225 * 29586890375401218041281275 := rfl
  have hBridge23 : ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH4) = N3.frac (31130553063278051781831130764547281571842644) (8842263455414234636695793857041473059495390561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8842263455414234636695793857041473059495390561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61895844187899642456870556999290311416467733933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8842263455414234636695793857041473059495390561875 + (31130553063278051781831130764547281571842644 : Int) * 7) * (61895844187899642456870556999290311416467733933125 : Int) = (8842481369285677583058266674956824890466393460383 : Int) * 7 * 8842263455414234636695793857041473059495390561875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH4)) = N3.frac (8842481369285677583058266674956824890466393460383) (61895844187899642456870556999290311416467733933125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61895844187899642456870556999290311416467733933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61895844187899642456870556999290311416467733933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8842481369285677583058266674956824890466393460383 : Int) * 61895844187899642456870556999290311416467733933125 = (8842481369285677583058266674956824890466393460383 : Int) * 61895844187899642456870556999290311416467733933125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH4)) = q11EdgeS000G017082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P06LogY ^ 2) 3 2 q11EdgeS000G017082P06LogH4 q11EdgeS000G017082P06LogH3 q11EdgeS000G017082P06LogH4_exact hBridge32
theorem q11EdgeS000G017082P06LogH2_exact : hsum (q11EdgeS000G017082P06LogY ^ 2) 2 4 = q11EdgeS000G017082P06LogH2 := by
  have hBridge1 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt2 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge6 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge8 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P06LogH2 = N3.frac (3699690917492937932773082565586006966816462263432696756092755546979294432) (18498035926063650022642877975033221216975072491523307655190905044143078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P06LogH3 = N3.frac (8842481369285677583058266674956824890466393460383) (61895844187899642456870556999290311416467733933125) := rfl
  have hInt19 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61895844187899642456870556999290311416467733933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18498035926063650022642877975033221216975072491523307655190905044143078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9469319381183201929 : Int) * (8842481369285677583058266674956824890466393460383 : Int) * (18498035926063650022642877975033221216975072491523307655190905044143078125 : Int) = (83732280207928244506970579362723421447765128035225054574538150678807 : Int) * 298857478539406242841225 * 61895844187899642456870556999290311416467733933125 := rfl
  have hBridge23 : ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH3) = N3.frac (83732280207928244506970579362723421447765128035225054574538150678807) (18498035926063650022642877975033221216975072491523307655190905044143078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18498035926063650022642877975033221216975072491523307655190905044143078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18498035926063650022642877975033221216975072491523307655190905044143078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18498035926063650022642877975033221216975072491523307655190905044143078125 + (83732280207928244506970579362723421447765128035225054574538150678807 : Int) * 5) * (18498035926063650022642877975033221216975072491523307655190905044143078125 : Int) = (3699690917492937932773082565586006966816462263432696756092755546979294432 : Int) * 5 * 18498035926063650022642877975033221216975072491523307655190905044143078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH3)) = N3.frac (3699690917492937932773082565586006966816462263432696756092755546979294432) (18498035926063650022642877975033221216975072491523307655190905044143078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18498035926063650022642877975033221216975072491523307655190905044143078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18498035926063650022642877975033221216975072491523307655190905044143078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3699690917492937932773082565586006966816462263432696756092755546979294432 : Int) * 18498035926063650022642877975033221216975072491523307655190905044143078125 = (3699690917492937932773082565586006966816462263432696756092755546979294432 : Int) * 18498035926063650022642877975033221216975072491523307655190905044143078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH3)) = q11EdgeS000G017082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P06LogY ^ 2) 2 3 q11EdgeS000G017082P06LogH3 q11EdgeS000G017082P06LogH2 q11EdgeS000G017082P06LogH3_exact hBridge32
theorem q11EdgeS000G017082P06LogH1_exact : hsum (q11EdgeS000G017082P06LogY ^ 2) 1 5 = q11EdgeS000G017082P06LogH1 := by
  have hBridge1 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt2 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge6 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge8 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P06LogH1 = N3.frac (1842793825153153727360172556611912966745857121120254067454012876338852549281589684202760716593703) (5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P06LogH2 = N3.frac (3699690917492937932773082565586006966816462263432696756092755546979294432) (18498035926063650022642877975033221216975072491523307655190905044143078125) := rfl
  have hInt19 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18498035926063650022642877975033221216975072491523307655190905044143078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9469319381183201929 : Int) * (3699690917492937932773082565586006966816462263432696756092755546979294432 : Int) * (5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 : Int) = (35033554909403339610226711886578080438567775472706577857181536142094524089775043455001359328 : Int) * 298857478539406242841225 * 18498035926063650022642877975033221216975072491523307655190905044143078125 := rfl
  have hBridge23 : ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH2) = N3.frac (35033554909403339610226711886578080438567775472706577857181536142094524089775043455001359328) (5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 + (35033554909403339610226711886578080438567775472706577857181536142094524089775043455001359328 : Int) * 3) * (5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 : Int) = (1842793825153153727360172556611912966745857121120254067454012876338852549281589684202760716593703 : Int) * 3 * 5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH2)) = N3.frac (1842793825153153727360172556611912966745857121120254067454012876338852549281589684202760716593703) (5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1842793825153153727360172556611912966745857121120254067454012876338852549281589684202760716593703 : Int) * 5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 = (1842793825153153727360172556611912966745857121120254067454012876338852549281589684202760716593703 : Int) * 5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH2)) = q11EdgeS000G017082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P06LogY ^ 2) 1 4 q11EdgeS000G017082P06LogH2 q11EdgeS000G017082P06LogH1 q11EdgeS000G017082P06LogH2_exact hBridge32
theorem q11EdgeS000G017082P06LogH0_exact : hsum (q11EdgeS000G017082P06LogY ^ 2) 0 6 = q11EdgeS000G017082P06LogH0 := by
  have hBridge1 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt2 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge6 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge8 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P06LogH0 = N3.frac (1652184188043407499917002242825603567097831007861571382824272517992819542073643679366597853539197161664160818032060181212) (1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P06LogH1 = N3.frac (1842793825153153727360172556611912966745857121120254067454012876338852549281589684202760716593703) (5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125) := rfl
  have hInt19 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9469319381183201929 : Int) * (1842793825153153727360172556611912966745857121120254067454012876338852549281589684202760716593703 : Int) * (1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 : Int) = (17450003284047487267281418441115430841635917498368840149933982642266724045949531067785826381678646710863231698853087 : Int) * 298857478539406242841225 * 5528276374794732972061686989700079165996255660034344082628467084408131364272499727477917145703125 := rfl
  have hBridge23 : ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH1) = N3.frac (17450003284047487267281418441115430841635917498368840149933982642266724045949531067785826381678646710863231698853087) (1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 + (17450003284047487267281418441115430841635917498368840149933982642266724045949531067785826381678646710863231698853087 : Int) * 1) * (1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 : Int) = (1652184188043407499917002242825603567097831007861571382824272517992819542073643679366597853539197161664160818032060181212 : Int) * 1 * 1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH1)) = N3.frac (1652184188043407499917002242825603567097831007861571382824272517992819542073643679366597853539197161664160818032060181212) (1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1652184188043407499917002242825603567097831007861571382824272517992819542073643679366597853539197161664160818032060181212 : Int) * 1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 = (1652184188043407499917002242825603567097831007861571382824272517992819542073643679366597853539197161664160818032060181212 : Int) * 1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P06LogY ^ 2) * q11EdgeS000G017082P06LogH1)) = q11EdgeS000G017082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P06LogY ^ 2) 0 5 q11EdgeS000G017082P06LogH1 q11EdgeS000G017082P06LogH0 q11EdgeS000G017082P06LogH1_exact hBridge32
theorem q11EdgeS000G017082P06LogP0_exact : (q11EdgeS000G017082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P06LogP0 := by
  have hBridge1 : q11EdgeS000G017082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082P06LogP1_exact : (q11EdgeS000G017082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P06LogP1 := by
  have hBridge1 : q11EdgeS000G017082P06LogP1 = N3.frac (9469319381183201929) (298857478539406242841225) := rfl
  have hBridge2 : q11EdgeS000G017082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt4 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge8 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge10 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9469319381183201929 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 1 * 298857478539406242841225 := rfl
  have hBridge15 : (q11EdgeS000G017082P06LogP0 * (q11EdgeS000G017082P06LogY ^ 2)) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9469319381183201929 : Int) * 298857478539406242841225 = (9469319381183201929 : Int) * 298857478539406242841225 := rfl
  have hBridge19 : (q11EdgeS000G017082P06LogP0 * (q11EdgeS000G017082P06LogY ^ 2)) = q11EdgeS000G017082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P06LogY ^ 2) 0 q11EdgeS000G017082P06LogP0 q11EdgeS000G017082P06LogP1 q11EdgeS000G017082P06LogP0_exact hBridge19
theorem q11EdgeS000G017082P06LogP2_exact : (q11EdgeS000G017082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P06LogP2 := by
  have hBridge1 : q11EdgeS000G017082P06LogP2 = N3.frac (89668009542851818314866134844789321041) (89315792478931662996927210677186596560559500625) := rfl
  have hBridge2 : q11EdgeS000G017082P06LogP1 = N3.frac (9469319381183201929) (298857478539406242841225) := rfl
  have hBridge3 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt4 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge8 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge10 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge9.trans hBridge8
  have hInt11 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89315792478931662996927210677186596560559500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9469319381183201929 : Int) * (9469319381183201929 : Int) * (89315792478931662996927210677186596560559500625 : Int) = (89668009542851818314866134844789321041 : Int) * 298857478539406242841225 * 298857478539406242841225 := rfl
  have hBridge15 : (q11EdgeS000G017082P06LogP1 * (q11EdgeS000G017082P06LogY ^ 2)) = N3.frac (89668009542851818314866134844789321041) (89315792478931662996927210677186596560559500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89315792478931662996927210677186596560559500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89315792478931662996927210677186596560559500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89668009542851818314866134844789321041 : Int) * 89315792478931662996927210677186596560559500625 = (89668009542851818314866134844789321041 : Int) * 89315792478931662996927210677186596560559500625 := rfl
  have hBridge19 : (q11EdgeS000G017082P06LogP1 * (q11EdgeS000G017082P06LogY ^ 2)) = q11EdgeS000G017082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P06LogY ^ 2) 1 q11EdgeS000G017082P06LogP1 q11EdgeS000G017082P06LogP2 q11EdgeS000G017082P06LogP1_exact hBridge19
theorem q11EdgeS000G017082P06LogP3_exact : (q11EdgeS000G017082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P06LogP3 := by
  have hBridge1 : q11EdgeS000G017082P06LogP3 = N3.frac (849095020636247025497893512382763949875711914834311488089) (26692692534002380985054657972630910847005876611144744091184567163265625) := rfl
  have hBridge2 : q11EdgeS000G017082P06LogP2 = N3.frac (89668009542851818314866134844789321041) (89315792478931662996927210677186596560559500625) := rfl
  have hBridge3 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt4 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge8 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge10 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge9.trans hBridge8
  have hInt11 : (89315792478931662996927210677186596560559500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26692692534002380985054657972630910847005876611144744091184567163265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89668009542851818314866134844789321041 : Int) * (9469319381183201929 : Int) * (26692692534002380985054657972630910847005876611144744091184567163265625 : Int) = (849095020636247025497893512382763949875711914834311488089 : Int) * 89315792478931662996927210677186596560559500625 * 298857478539406242841225 := rfl
  have hBridge15 : (q11EdgeS000G017082P06LogP2 * (q11EdgeS000G017082P06LogY ^ 2)) = N3.frac (849095020636247025497893512382763949875711914834311488089) (26692692534002380985054657972630910847005876611144744091184567163265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26692692534002380985054657972630910847005876611144744091184567163265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26692692534002380985054657972630910847005876611144744091184567163265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (849095020636247025497893512382763949875711914834311488089 : Int) * 26692692534002380985054657972630910847005876611144744091184567163265625 = (849095020636247025497893512382763949875711914834311488089 : Int) * 26692692534002380985054657972630910847005876611144744091184567163265625 := rfl
  have hBridge19 : (q11EdgeS000G017082P06LogP2 * (q11EdgeS000G017082P06LogY ^ 2)) = q11EdgeS000G017082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P06LogY ^ 2) 2 q11EdgeS000G017082P06LogP2 q11EdgeS000G017082P06LogP3 q11EdgeS000G017082P06LogP2_exact hBridge19
theorem q11EdgeS000G017082P06LogP4_exact : (q11EdgeS000G017082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P06LogP4 := by
  have hBridge1 : q11EdgeS000G017082P06LogP4 = N3.frac (8040351935376964755335659473871996437811299118282056910998047932913765323681) (7977310786139585818270832596969811206343803261232819744052622055422988981634198740949375390625) := rfl
  have hBridge2 : q11EdgeS000G017082P06LogP3 = N3.frac (849095020636247025497893512382763949875711914834311488089) (26692692534002380985054657972630910847005876611144744091184567163265625) := rfl
  have hBridge3 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt4 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge8 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge10 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge9.trans hBridge8
  have hInt11 : (26692692534002380985054657972630910847005876611144744091184567163265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7977310786139585818270832596969811206343803261232819744052622055422988981634198740949375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (849095020636247025497893512382763949875711914834311488089 : Int) * (9469319381183201929 : Int) * (7977310786139585818270832596969811206343803261232819744052622055422988981634198740949375390625 : Int) = (8040351935376964755335659473871996437811299118282056910998047932913765323681 : Int) * 26692692534002380985054657972630910847005876611144744091184567163265625 * 298857478539406242841225 := rfl
  have hBridge15 : (q11EdgeS000G017082P06LogP3 * (q11EdgeS000G017082P06LogY ^ 2)) = N3.frac (8040351935376964755335659473871996437811299118282056910998047932913765323681) (7977310786139585818270832596969811206343803261232819744052622055422988981634198740949375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7977310786139585818270832596969811206343803261232819744052622055422988981634198740949375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7977310786139585818270832596969811206343803261232819744052622055422988981634198740949375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8040351935376964755335659473871996437811299118282056910998047932913765323681 : Int) * 7977310786139585818270832596969811206343803261232819744052622055422988981634198740949375390625 = (8040351935376964755335659473871996437811299118282056910998047932913765323681 : Int) * 7977310786139585818270832596969811206343803261232819744052622055422988981634198740949375390625 := rfl
  have hBridge19 : (q11EdgeS000G017082P06LogP3 * (q11EdgeS000G017082P06LogY ^ 2)) = q11EdgeS000G017082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P06LogY ^ 2) 3 q11EdgeS000G017082P06LogP3 q11EdgeS000G017082P06LogP4 q11EdgeS000G017082P06LogP3_exact hBridge19
theorem q11EdgeS000G017082P06LogP5_exact : (q11EdgeS000G017082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P06LogP5 := by
  have hBridge1 : q11EdgeS000G017082P06LogP5 = N3.frac (76136660413198959883053826701694864839829970808024651468324079336489929477762495959412668580649) (2384078987070885212741320290630826048581514245229542588721677610404296212625682149834819722529315271309451594228515625) := rfl
  have hBridge2 : q11EdgeS000G017082P06LogP4 = N3.frac (8040351935376964755335659473871996437811299118282056910998047932913765323681) (7977310786139585818270832596969811206343803261232819744052622055422988981634198740949375390625) := rfl
  have hBridge3 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt4 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge8 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge10 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge9.trans hBridge8
  have hInt11 : (7977310786139585818270832596969811206343803261232819744052622055422988981634198740949375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2384078987070885212741320290630826048581514245229542588721677610404296212625682149834819722529315271309451594228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8040351935376964755335659473871996437811299118282056910998047932913765323681 : Int) * (9469319381183201929 : Int) * (2384078987070885212741320290630826048581514245229542588721677610404296212625682149834819722529315271309451594228515625 : Int) = (76136660413198959883053826701694864839829970808024651468324079336489929477762495959412668580649 : Int) * 7977310786139585818270832596969811206343803261232819744052622055422988981634198740949375390625 * 298857478539406242841225 := rfl
  have hBridge15 : (q11EdgeS000G017082P06LogP4 * (q11EdgeS000G017082P06LogY ^ 2)) = N3.frac (76136660413198959883053826701694864839829970808024651468324079336489929477762495959412668580649) (2384078987070885212741320290630826048581514245229542588721677610404296212625682149834819722529315271309451594228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2384078987070885212741320290630826048581514245229542588721677610404296212625682149834819722529315271309451594228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2384078987070885212741320290630826048581514245229542588721677610404296212625682149834819722529315271309451594228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76136660413198959883053826701694864839829970808024651468324079336489929477762495959412668580649 : Int) * 2384078987070885212741320290630826048581514245229542588721677610404296212625682149834819722529315271309451594228515625 = (76136660413198959883053826701694864839829970808024651468324079336489929477762495959412668580649 : Int) * 2384078987070885212741320290630826048581514245229542588721677610404296212625682149834819722529315271309451594228515625 := rfl
  have hBridge19 : (q11EdgeS000G017082P06LogP4 * (q11EdgeS000G017082P06LogY ^ 2)) = q11EdgeS000G017082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P06LogY ^ 2) 4 q11EdgeS000G017082P06LogP4 q11EdgeS000G017082P06LogP5 q11EdgeS000G017082P06LogP4_exact hBridge19
theorem q11EdgeS000G017082P06LogP6_exact : (q11EdgeS000G017082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P06LogP6 := by
  have hBridge1 : q11EdgeS000G017082P06LogP6 = N3.frac (720962354069268762084959081163943564638559610125143189158815116878555363446693606672800623831288443849281588871921) (712499834714786450959984074565027211111615674457355301565670130679028194431377893848858581454691436822245367429178478002099669874414306640625) := rfl
  have hBridge2 : q11EdgeS000G017082P06LogP5 = N3.frac (76136660413198959883053826701694864839829970808024651468324079336489929477762495959412668580649) (2384078987070885212741320290630826048581514245229542588721677610404296212625682149834819722529315271309451594228515625) := rfl
  have hBridge3 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hInt4 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge8 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge10 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge9.trans hBridge8
  have hInt11 : (2384078987070885212741320290630826048581514245229542588721677610404296212625682149834819722529315271309451594228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712499834714786450959984074565027211111615674457355301565670130679028194431377893848858581454691436822245367429178478002099669874414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76136660413198959883053826701694864839829970808024651468324079336489929477762495959412668580649 : Int) * (9469319381183201929 : Int) * (712499834714786450959984074565027211111615674457355301565670130679028194431377893848858581454691436822245367429178478002099669874414306640625 : Int) = (720962354069268762084959081163943564638559610125143189158815116878555363446693606672800623831288443849281588871921 : Int) * 2384078987070885212741320290630826048581514245229542588721677610404296212625682149834819722529315271309451594228515625 * 298857478539406242841225 := rfl
  have hBridge15 : (q11EdgeS000G017082P06LogP5 * (q11EdgeS000G017082P06LogY ^ 2)) = N3.frac (720962354069268762084959081163943564638559610125143189158815116878555363446693606672800623831288443849281588871921) (712499834714786450959984074565027211111615674457355301565670130679028194431377893848858581454691436822245367429178478002099669874414306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712499834714786450959984074565027211111615674457355301565670130679028194431377893848858581454691436822245367429178478002099669874414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712499834714786450959984074565027211111615674457355301565670130679028194431377893848858581454691436822245367429178478002099669874414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (720962354069268762084959081163943564638559610125143189158815116878555363446693606672800623831288443849281588871921 : Int) * 712499834714786450959984074565027211111615674457355301565670130679028194431377893848858581454691436822245367429178478002099669874414306640625 = (720962354069268762084959081163943564638559610125143189158815116878555363446693606672800623831288443849281588871921 : Int) * 712499834714786450959984074565027211111615674457355301565670130679028194431377893848858581454691436822245367429178478002099669874414306640625 := rfl
  have hBridge19 : (q11EdgeS000G017082P06LogP5 * (q11EdgeS000G017082P06LogY ^ 2)) = q11EdgeS000G017082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P06LogY ^ 2) 5 q11EdgeS000G017082P06LogP5 q11EdgeS000G017082P06LogP6 q11EdgeS000G017082P06LogP5_exact hBridge19
def q11EdgeS000G017082P06LogPositive : QI := ⟨((187436266041 : Rat) / 274877906944), ((374872532083 : Rat) / 549755813888)⟩
theorem q11EdgeS000G017082P06LogPositive_exact : logPos q11EdgeS000G017082P06LogArgument q11EdgeS000G017082P06LogK = q11EdgeS000G017082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082P06LogArgument q11EdgeS000G017082P06LogK q11EdgeS000G017082P06LogDown q11EdgeS000G017082P06LogUp q11EdgeS000G017082P06LogY q11EdgeS000G017082P06LogH0 q11EdgeS000G017082P06LogP6 q11EdgeS000G017082P06LogPositive
    q11EdgeS000G017082P06LogDown_exact q11EdgeS000G017082P06LogUp_exact q11EdgeS000G017082P06LogY_exact q11EdgeS000G017082P06LogH0_exact q11EdgeS000G017082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P06LogDown = N3.frac (271800681021) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G017082P06LogUp = N3.frac (1087202724085) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G017082P06LogY = N3.frac (-3077225923) (546678587965) := rfl
  have hBridge7 : q11EdgeS000G017082P06LogH0 = N3.frac (1652184188043407499917002242825603567097831007861571382824272517992819542073643679366597853539197161664160818032060181212) (1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125) := rfl
  have hBridge8 : q11EdgeS000G017082P06LogP6 = N3.frac (720962354069268762084959081163943564638559610125143189158815116878555363446693606672800623831288443849281588871921) (712499834714786450959984074565027211111615674457355301565670130679028194431377893848858581454691436822245367429178478002099669874414306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (271800681021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271800681020 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (546678587965 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546678587964 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3077225923 : Int) * 1 < (0 : Int) * 546678587965 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3077225922 rfl
  have hBridge16 : q11EdgeS000G017082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G017082P06LogY) = N3.frac (3077225923) (546678587965) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3077225923) (546678587965))
  have hInt18 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3077225923 : Int) * (1652184188043407499917002242825603567097831007861571382824272517992819542073643679366597853539197161664160818032060181212 : Int) * (903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625 : Int) = (-5084144013017880207997219650072088064794715454464844254741808345983988222730005505211995135226974802480977489289141434721643958676 : Int) * 546678587965 * 1652166738040123452429734961407162451666989371944073013984122584010177275349597729835530067712815483017449954800361328125 := rfl
  have hBridge22 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogH0) = N3.frac (-5084144013017880207997219650072088064794715454464844254741808345983988222730005505211995135226974802480977489289141434721643958676) (903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5084144013017880207997219650072088064794715454464844254741808345983988222730005505211995135226974802480977489289141434721643958676 : Int) * (903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625 : Int) = (-10168288026035760415994439300144176129589430908929688509483616691967976445460011010423990270453949604961954978578282869443287917352 : Int) * 1 * 903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogH0)) = N3.frac (-10168288026035760415994439300144176129589430908929688509483616691967976445460011010423990270453949604961954978578282869443287917352) (903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (712499834714786450959984074565027211111615674457355301565670130679028194431377893848858581454691436822245367429178478002099669874414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (389508403567175345517317812602096347342300014922108113868227300758588159970169143098609668436623650306762104166945892494155661832137462035691397705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3077225923 : Int) * (720962354069268762084959081163943564638559610125143189158815116878555363446693606672800623831288443849281588871921 : Int) * (389508403567175345517317812602096347342300014922108113868227300758588159970169143098609668436623650306762104166945892494155661832137462035691397705078125 : Int) = (2218564045449058372341955612951948150014801757657863895766398441622965407188852195091907858664212377903339210203303628008083 : Int) * 546678587965 * 712499834714786450959984074565027211111615674457355301565670130679028194431377893848858581454691436822245367429178478002099669874414306640625 := rfl
  have hBridge32 : ((-q11EdgeS000G017082P06LogY) * q11EdgeS000G017082P06LogP6) = N3.frac (2218564045449058372341955612951948150014801757657863895766398441622965407188852195091907858664212377903339210203303628008083) (389508403567175345517317812602096347342300014922108113868227300758588159970169143098609668436623650306762104166945892494155661832137462035691397705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (546678587965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3077225923 : Int) * (-3077225923 : Int) * (298857478539406242841225 : Int) = (9469319381183201929 : Int) * 546678587965 * 546678587965 := rfl
  have hBridge37 : (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) = N3.frac (9469319381183201929) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G017082P06LogY ^ 2) = (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogY) := pow_two q11EdgeS000G017082P06LogY
  have hBridge39 : (q11EdgeS000G017082P06LogY ^ 2) = N3.frac (9469319381183201929) (298857478539406242841225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 298857478539406242841225 - (9469319381183201929 : Int) * 1) * (298857478539406242841225 : Int) = (298848009220025059639296 : Int) * 1 * 298857478539406242841225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G017082P06LogY ^ 2)) = N3.frac (298848009220025059639296) (298857478539406242841225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (389508403567175345517317812602096347342300014922108113868227300758588159970169143098609668436623650306762104166945892494155661832137462035691397705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (298857478539406242841225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (389496061967115482716740046583362885067104937456748882950757090263635256676317721615288973745990179842221397124536569249594263320969982928486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (298848009220025059639296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2218564045449058372341955612951948150014801757657863895766398441622965407188852195091907858664212377903339210203303628008083 : Int) * 298857478539406242841225 * (389496061967115482716740046583362885067104937456748882950757090263635256676317721615288973745990179842221397124536569249594263320969982928486400000000000 : Int) = (2218564045449058372341955612951948150014801757657863895766398441622965407188852195091907858664212377903339210203303628008083 : Int) * 389508403567175345517317812602096347342300014922108113868227300758588159970169143098609668436623650306762104166945892494155661832137462035691397705078125 * (298848009220025059639296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G017082P06LogY) * q11EdgeS000G017082P06LogP6) / ((1 : Rat) - (q11EdgeS000G017082P06LogY ^ 2))) = N3.frac (2218564045449058372341955612951948150014801757657863895766398441622965407188852195091907858664212377903339210203303628008083) (389496061967115482716740046583362885067104937456748882950757090263635256676317721615288973745990179842221397124536569249594263320969982928486400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (389496061967115482716740046583362885067104937456748882950757090263635256676317721615288973745990179842221397124536569249594263320969982928486400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (194748030983557741358370023291681442533552468728374441475378545131817628338158860807644486872995089921110698562268284624797131660484991464243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2218564045449058372341955612951948150014801757657863895766398441622965407188852195091907858664212377903339210203303628008083 : Int) * (194748030983557741358370023291681442533552468728374441475378545131817628338158860807644486872995089921110698562268284624797131660484991464243200000000000 : Int) = (2218564045449058372341955612951948150014801757657863895766398441622965407188852195091907858664212377903339210203303628008083 : Int) * 1 * 389496061967115482716740046583362885067104937456748882950757090263635256676317721615288973745990179842221397124536569249594263320969982928486400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G017082P06LogY) * q11EdgeS000G017082P06LogP6) / ((1 : Rat) - (q11EdgeS000G017082P06LogY ^ 2)))) = N3.frac (2218564045449058372341955612951948150014801757657863895766398441622965407188852195091907858664212377903339210203303628008083) (194748030983557741358370023291681442533552468728374441475378545131817628338158860807644486872995089921110698562268284624797131660484991464243200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G017082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G017082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G017082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G017082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087202724085 : Int) * 274877906944 - (271800681021 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G017082P06LogUp - q11EdgeS000G017082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087202724084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (271800681021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1087202724084 : Int) = (1 : Int) * 1099511627776 * (271800681021 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G017082P06LogUp - q11EdgeS000G017082P06LogDown) / q11EdgeS000G017082P06LogDown) = N3.frac (1) (1087202724084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (194748030983557741358370023291681442533552468728374441475378545131817628338158860807644486872995089921110698562268284624797131660484991464243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (333235519682976579657655373187988246112967557601885155413425510558887941823071828493080566427124931642789417539881287024652869730163207616593920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10168288026035760415994439300144176129589430908929688509483616691967976445460011010423990270453949604961954978578282869443287917352 : Int) * 194748030983557741358370023291681442533552468728374441475378545131817628338158860807644486872995089921110698562268284624797131660484991464243200000000000 - (2218564045449058372341955612951948150014801757657863895766398441622965407188852195091907858664212377903339210203303628008083 : Int) * 903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625) * (333235519682976579657655373187988246112967557601885155413425510558887941823071828493080566427124931642789417539881287024652869730163207616593920000000000 : Int) = (-3751571152785932521579021637686381182537338823317192118588197241901457106346787406601018089674019374302515322281544175125086768816741412324390055060083 : Int) * 903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625 * 194748030983557741358370023291681442533552468728374441475378545131817628338158860807644486872995089921110698562268284624797131660484991464243200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P06LogY) * q11EdgeS000G017082P06LogP6) / ((1 : Rat) - (q11EdgeS000G017082P06LogY ^ 2))))) = N3.frac (-3751571152785932521579021637686381182537338823317192118588197241901457106346787406601018089674019374302515322281544175125086768816741412324390055060083) (333235519682976579657655373187988246112967557601885155413425510558887941823071828493080566427124931642789417539881287024652869730163207616593920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G017082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (333235519682976579657655373187988246112967557601885155413425510558887941823071828493080566427124931642789417539881287024652869730163207616593920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16271265609520340803596453768944738579734744023529548604171167507758200284329679125638699532574459552870577028314515968000628404793125371904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3751571152785932521579021637686381182537338823317192118588197241901457106346787406601018089674019374302515322281544175125086768816741412324390055060083 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 333235519682976579657655373187988246112967557601885155413425510558887941823071828493080566427124931642789417539881287024652869730163207616593920000000000) * (16271265609520340803596453768944738579734744023529548604171167507758200284329679125638699532574459552870577028314515968000628404793125371904000000000000000000000 : Int) = (11095199696186398625575648454266868523257459440302823858279286298462969910649278253631429497903528179352335391101875096783480203321322526120382684808027863185593 : Int) * 333235519682976579657655373187988246112967557601885155413425510558887941823071828493080566427124931642789417539881287024652869730163207616593920000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P06LogY) * q11EdgeS000G017082P06LogP6) / ((1 : Rat) - (q11EdgeS000G017082P06LogY ^ 2))))) + ((q11EdgeS000G017082P06LogK : Rat) * L2.lo)) = N3.frac (11095199696186398625575648454266868523257459440302823858279286298462969910649278253631429497903528179352335391101875096783480203321322526120382684808027863185593) (16271265609520340803596453768944738579734744023529548604171167507758200284329679125638699532574459552870577028314515968000628404793125371904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (194748030983557741358370023291681442533552468728374441475378545131817628338158860807644486872995089921110698562268284624797131660484991464243200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14995598385733946084594491793459471075083540092084831993604147975149957382038232282188625489220621923925523789294657916109379137857344342746726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10168288026035760415994439300144176129589430908929688509483616691967976445460011010423990270453949604961954978578282869443287917352 : Int) * 194748030983557741358370023291681442533552468728374441475378545131817628338158860807644486872995089921110698562268284624797131660484991464243200000000000 + (2218564045449058372341955612951948150014801757657863895766398441622965407188852195091907858664212377903339210203303628008083 : Int) * 903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625) * (14995598385733946084594491793459471075083540092084831993604147975149957382038232282188625489220621923925523789294657916109379137857344342746726400000000000 : Int) = (-168820701875366963471055973354228290215025257708612480941868860783286099106294393349020454025394199136529951458515677646340198399639125183288793764458953 : Int) * 903204179434514740488568357081261338514677310257048022235701833156150800077449088677257129104542805390568978745314604331167041015625 * 194748030983557741358370023291681442533552468728374441475378545131817628338158860807644486872995089921110698562268284624797131660484991464243200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P06LogY) * q11EdgeS000G017082P06LogP6) / ((1 : Rat) - (q11EdgeS000G017082P06LogY ^ 2))))) = N3.frac (-168820701875366963471055973354228290215025257708612480941868860783286099106294393349020454025394199136529951458515677646340198399639125183288793764458953) (14995598385733946084594491793459471075083540092084831993604147975149957382038232282188625489220621923925523789294657916109379137857344342746726400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14995598385733946084594491793459471075083540092084831993604147975149957382038232282188625489220621923925523789294657916109379137857344342746726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087202724084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14995598385733946084594491793459471075083540092084831993604147975149957382038232282188625489220621923925523789294657916109379137857344342746726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-168820701875366963471055973354228290215025257708612480941868860783286099106294393349020454025394199136529951458515677646340198399639125183288793764458953 : Int) * 1087202724084 + (1 : Int) * 14995598385733946084594491793459471075083540092084831993604147975149957382038232282188625489220621923925523789294657916109379137857344342746726400000000000) * (14995598385733946084594491793459471075083540092084831993604147975149957382038232282188625489220621923925523789294657916109379137857344342746726400000000000 : Int) = (-168820701861574137116276394388794234550938262283369016893700801729050294032470691490969331881487271959687778608081593128853103861564307779999193764458953 : Int) * 14995598385733946084594491793459471075083540092084831993604147975149957382038232282188625489220621923925523789294657916109379137857344342746726400000000000 * 1087202724084 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P06LogY) * q11EdgeS000G017082P06LogP6) / ((1 : Rat) - (q11EdgeS000G017082P06LogY ^ 2))))) + ((q11EdgeS000G017082P06LogUp - q11EdgeS000G017082P06LogDown) / q11EdgeS000G017082P06LogDown)) = N3.frac (-168820701861574137116276394388794234550938262283369016893700801729050294032470691490969331881487271959687778608081593128853103861564307779999193764458953) (14995598385733946084594491793459471075083540092084831993604147975149957382038232282188625489220621923925523789294657916109379137857344342746726400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G017082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14995598385733946084594491793459471075083540092084831993604147975149957382038232282188625489220621923925523789294657916109379137857344342746726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (146441390485683067232368083920502647217612696211765937437540507569823802558967112130748295793170135975835193254830643712005655643138128347136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-168820701861574137116276394388794234550938262283369016893700801729050294032470691490969331881487271959687778608081593128853103861564307779999193764458953 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14995598385733946084594491793459471075083540092084831993604147975149957382038232282188625489220621923925523789294657916109379137857344342746726400000000000) * (146441390485683067232368083920502647217612696211765937437540507569823802558967112130748295793170135975835193254830643712005655643138128347136000000000000000000000 : Int) = (99856797265812283200198171808058329060370225554125454758867596356563214623057751253202654929724349631418225906477505916712467577201314001594261915724419971236223 : Int) * 14995598385733946084594491793459471075083540092084831993604147975149957382038232282188625489220621923925523789294657916109379137857344342746726400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P06LogY) * q11EdgeS000G017082P06LogP6) / ((1 : Rat) - (q11EdgeS000G017082P06LogY ^ 2))))) + ((q11EdgeS000G017082P06LogUp - q11EdgeS000G017082P06LogDown) / q11EdgeS000G017082P06LogDown)) + ((q11EdgeS000G017082P06LogK : Rat) * L2.hi)) = N3.frac (99856797265812283200198171808058329060370225554125454758867596356563214623057751253202654929724349631418225906477505916712467577201314001594261915724419971236223) (146441390485683067232368083920502647217612696211765937437540507569823802558967112130748295793170135975835193254830643712005655643138128347136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16271265609520340803596453768944738579734744023529548604171167507758200284329679125638699532574459552870577028314515968000628404793125371904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749745064164 : Int) * 16271265609520340803596453768944738579734744023529548604171167507758200284329679125638699532574459552870577028314515968000628404793125371904000000000000000000000 ≤ (11095199696186398625575648454266868523257459440302823858279286298462969910649278253631429497903528179352335391101875096783480203321322526120382684808027863185593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14373327262319824017370245679554655120378814801798191303589973345378889908333431862135662318598434816145054709008146036156025159457401057063861923554384221831168 rfl
  have hInt115 : (11095199696186398625575648454266868523257459440302823858279286298462969910649278253631429497903528179352335391101875096783480203321322526120382684808027863185593 : Int) * 1099511627776 < ((749745064164 : Int)+1) * 16271265609520340803596453768944738579734744023529548604171167507758200284329679125638699532574459552870577028314515968000628404793125371904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1897938347200516786226208089390083459355929221731357300581194162379310375996247263503037213976024736725522319306369931844603245335724314840138076445615778168831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P06LogY) * q11EdgeS000G017082P06LogP6) / ((1 : Rat) - (q11EdgeS000G017082P06LogY ^ 2))))) + ((q11EdgeS000G017082P06LogK : Rat) * L2.lo))) = N3.frac (749745064164) 1099511627776 := root129_rdn_cert (749745064164 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (146441390485683067232368083920502647217612696211765937437540507569823802558967112130748295793170135975835193254830643712005655643138128347136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749745064166 : Int)-1) * 146441390485683067232368083920502647217612696211765937437540507569823802558967112130748295793170135975835193254830643712005655643138128347136000000000000000000000 < (99856797265812283200198171808058329060370225554125454758867596356563214623057751253202654929724349631418225906477505916712467577201314001594261915724419971236223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131017900319172326582164421900921632811645161968572912741131943924385662270324156071307384259267341556999506747262237354749324757521464078001132807382649744130047 rfl
  have hInt119 : (99856797265812283200198171808058329060370225554125454758867596356563214623057751253202654929724349631418225906477505916712467577201314001594261915724419971236223 : Int) * 1099511627776 ≤ (749745064166 : Int) * 146441390485683067232368083920502647217612696211765937437540507569823802558967112130748295793170135975835193254830643712005655643138128347136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15423490166510740650203662019581014405967534243193024696408563645438140288642956059440911533902794418835686507568406357256330885616664269134867192617350255869952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P06LogY) * q11EdgeS000G017082P06LogP6) / ((1 : Rat) - (q11EdgeS000G017082P06LogY ^ 2))))) + ((q11EdgeS000G017082P06LogUp - q11EdgeS000G017082P06LogDown) / q11EdgeS000G017082P06LogDown)) + ((q11EdgeS000G017082P06LogK : Rat) * L2.hi))) = N3.frac (749745064166) 1099511627776 := root129_rup_cert (749745064166 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G017082P06LogPositive.lo = N3.frac (187436266041) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G017082P06LogPositive.hi = N3.frac (374872532083) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749745064164 : Int) * 274877906944 = (187436266041 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P06LogY) * q11EdgeS000G017082P06LogP6) / ((1 : Rat) - (q11EdgeS000G017082P06LogY ^ 2))))) + ((q11EdgeS000G017082P06LogK : Rat) * L2.lo))) = q11EdgeS000G017082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749745064166 : Int) * 549755813888 = (374872532083 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G017082P06LogY * q11EdgeS000G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P06LogY) * q11EdgeS000G017082P06LogP6) / ((1 : Rat) - (q11EdgeS000G017082P06LogY ^ 2))))) + ((q11EdgeS000G017082P06LogUp - q11EdgeS000G017082P06LogDown) / q11EdgeS000G017082P06LogDown)) + ((q11EdgeS000G017082P06LogK : Rat) * L2.hi))) = q11EdgeS000G017082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G017082P06LogValue : QI := ⟨((187436266041 : Rat) / 274877906944), ((374872532083 : Rat) / 549755813888)⟩
theorem q11EdgeS000G017082P06LogValue_exact : logI q11EdgeS000G017082P06LogArgument = q11EdgeS000G017082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082P06LogArgument q11EdgeS000G017082P06LogK q11EdgeS000G017082P06LogPositive q11EdgeS000G017082P06LogValue q11EdgeS000G017082P06LogK_exact q11EdgeS000G017082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P06LogArgument = N3.frac (3091129613983499383133081405942588424735121) (1563063115207179488583807040719528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt7 : (0 : Int) * 1563063115207179488583807040719528025000000 < (3091129613983499383133081405942588424735121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3091129613983499383133081405942588424735120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P06LogPositive.lo = N3.frac (187436266041) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G017082P06LogPositive.hi = N3.frac (374872532083) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G017082P06LogValue.lo = N3.frac (187436266041) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G017082P06LogValue.hi = N3.frac (374872532083) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187436266041 : Int) * 274877906944 = (187436266041 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G017082P06LogPositive.lo = q11EdgeS000G017082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (374872532083 : Int) * 549755813888 = (374872532083 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G017082P06LogPositive.hi = q11EdgeS000G017082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082P06AtanMagnitude : Rat := ((1757740945293801432489 : Rat) / 38423732525000000000)
def q11EdgeS000G017082P06AtanReduced : Rat := ((38423732525000000000 : Rat) / 1757740945293801432489)
def q11EdgeS000G017082P06AtanRatio : Rat := ((38423732525000000000 : Rat) / 1757740945293801432489)
def q11EdgeS000G017082P06AtanDown : Rat := ((24035021091 : Rat) / 1099511627776)
def q11EdgeS000G017082P06AtanUp : Rat := ((6008755273 : Rat) / 274877906944)
def q11EdgeS000G017082P06AtanIndex : Nat := 0
theorem q11EdgeS000G017082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082P06AtanArgument = q11EdgeS000G017082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082P06AtanArgument = N3.frac (1757740945293801432489) (38423732525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (0 : Int) * 38423732525000000000 ≤ (1757740945293801432489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757740945293801432489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082P06AtanMagnitude = N3.frac (1757740945293801432489) (38423732525000000000) := rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1757740945293801432489 : Int) * 38423732525000000000 = (1757740945293801432489 : Int) * 38423732525000000000 := rfl
  have hBridge11 : q11EdgeS000G017082P06AtanArgument = q11EdgeS000G017082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082P06AtanMagnitude = q11EdgeS000G017082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G017082P06AtanMagnitude = N3.frac (1757740945293801432489) (38423732525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (1 : Int) * 38423732525000000000 < (1757740945293801432489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1719317212768801432488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1757740945293801432489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1757740945293801432489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38423732525000000000 * (1757740945293801432489 : Int) = (38423732525000000000 : Int) * 1 * (1757740945293801432489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082P06AtanMagnitude) = N3.frac (38423732525000000000) (1757740945293801432489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082P06AtanReduced = N3.frac (38423732525000000000) (1757740945293801432489) := rfl
  have hInt14 : (1757740945293801432489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1757740945293801432489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38423732525000000000 : Int) * 1757740945293801432489 = (38423732525000000000 : Int) * 1757740945293801432489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082P06AtanMagnitude) = q11EdgeS000G017082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082P06AtanIndex_exact : atIdx q11EdgeS000G017082P06AtanReduced = q11EdgeS000G017082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G017082P06AtanReduced = N3.frac (38423732525000000000) (1757740945293801432489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1757740945293801432489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1757740945293801432488 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38423732525000000000 : Int) * 8 < (1 : Int) * 1757740945293801432489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1450351085093801432488 rfl
  have hBridge13 : q11EdgeS000G017082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082P06AtanIndex]
theorem q11EdgeS000G017082P06AtanRatio_exact : (q11EdgeS000G017082P06AtanReduced - (q11EdgeS000G017082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082P06AtanReduced * ((q11EdgeS000G017082P06AtanIndex : Rat) / 4)) = q11EdgeS000G017082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G017082P06AtanReduced = N3.frac (38423732525000000000) (1757740945293801432489) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1757740945293801432489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1757740945293801432489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38423732525000000000 : Int) * 1 - (0 : Int) * 1757740945293801432489) * (1757740945293801432489 : Int) = (38423732525000000000 : Int) * 1757740945293801432489 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082P06AtanReduced - ((q11EdgeS000G017082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (38423732525000000000) (1757740945293801432489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1757740945293801432489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38423732525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1757740945293801432489 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082P06AtanReduced * ((q11EdgeS000G017082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082P06AtanReduced * ((q11EdgeS000G017082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1757740945293801432489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1757740945293801432489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38423732525000000000 : Int) * 1 * (1757740945293801432489 : Int) = (38423732525000000000 : Int) * 1757740945293801432489 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P06AtanReduced - ((q11EdgeS000G017082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P06AtanReduced * ((q11EdgeS000G017082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38423732525000000000) (1757740945293801432489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082P06AtanRatio = N3.frac (38423732525000000000) (1757740945293801432489) := rfl
  have hInt35 : (1757740945293801432489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1757740945293801432489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38423732525000000000 : Int) * 1757740945293801432489 = (38423732525000000000 : Int) * 1757740945293801432489 := rfl
  have hBridge38 : ((q11EdgeS000G017082P06AtanReduced - ((q11EdgeS000G017082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P06AtanReduced * ((q11EdgeS000G017082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082P06AtanDown_exact : rdn q11EdgeS000G017082P06AtanRatio = q11EdgeS000G017082P06AtanDown := by
  have hBridge1 : q11EdgeS000G017082P06AtanRatio = N3.frac (38423732525000000000) (1757740945293801432489) := rfl
  have hInt2 : 0 < (1757740945293801432489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24035021091 : Int) * 1757740945293801432489 ≤ (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1141589992960872374501 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 < ((24035021091 : Int)+1) * 1757740945293801432489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616150952332929057987 rfl
  have hBridge5 : (rdn q11EdgeS000G017082P06AtanRatio) = N3.frac (24035021091) 1099511627776 := root129_rdn_cert (24035021091 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24035021091 : Int) * 1099511627776 = (24035021091 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082P06AtanRatio) = q11EdgeS000G017082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082P06AtanUp_exact : rup q11EdgeS000G017082P06AtanRatio = q11EdgeS000G017082P06AtanUp := by
  have hBridge1 : q11EdgeS000G017082P06AtanRatio = N3.frac (38423732525000000000) (1757740945293801432489) := rfl
  have hInt2 : 0 < (1757740945293801432489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24035021092 : Int)-1) * 1757740945293801432489 < (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1141589992960872374500 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 ≤ (24035021092 : Int) * 1757740945293801432489 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616150952332929057988 rfl
  have hBridge5 : (rup q11EdgeS000G017082P06AtanRatio) = N3.frac (24035021092) 1099511627776 := root129_rup_cert (24035021092 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P06AtanUp = N3.frac (6008755273) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24035021092 : Int) * 274877906944 = (6008755273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082P06AtanRatio) = q11EdgeS000G017082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082P06AtanH0 : Rat := ((994007895155000624598262067600745754241049086037615517487606016822976219573572006750296650783051052152067239514621242070437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G017082P06AtanH1 : Rat := ((822119313079881590283771875551920659866325506511518440805646725767117190125844042038260047731658249 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G017082P06AtanH2 : Rat := ((136000805644818265236191489538289727184130667943826814317377709358056720277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G017082P06AtanH3 : Rat := ((16070545360768030560432858815501611429162193779895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G017082P06AtanH4 : Rat := ((13292984875611317588295407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G017082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P06AtanP1 : Rat := ((577682238844814830281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082P06AtanP2 : Rat := ((333716769076757688418348595218714834538961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082P06AtanP3 : Rat := ((192782250300319450858723012353012332896260029690687334097078041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082P06AtanP4 : Rat := ((111366881963030016555651769755485011898511696256516497082235793066995087585426959521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082P06AtanP5 : Rat := ((64334669705569406709567329453980864506306224758521096387828850505452269351272353542769894894655472055401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082P06AtanP6 : Rat := ((37164996030855019000809881460467969908785001479550226655118526574398770654860801339255992931411925165975080665889534044397681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082P06AtanH6_exact : hsum (-q11EdgeS000G017082P06AtanDown ^ 2) 6 0 = q11EdgeS000G017082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge8 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (-577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082P06AtanH5_exact : hsum (-q11EdgeS000G017082P06AtanDown ^ 2) 5 1 = q11EdgeS000G017082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge8 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (-577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-577682238844814830281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH6)) = q11EdgeS000G017082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P06AtanDown ^ 2) 5 0 q11EdgeS000G017082P06AtanH6 q11EdgeS000G017082P06AtanH5 q11EdgeS000G017082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_99e502085a04c391 : q11EdgeS000G017082P06AtanH4 = N3.frac (13292984875611317588295407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanH4_exact : hsum (-q11EdgeS000G017082P06AtanDown ^ 2) 4 2 = q11EdgeS000G017082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge8 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (-577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P06AtanH4 = N3.frac (13292984875611317588295407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_99e502085a04c391
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-577682238844814830281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-577682238844814830281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH5) = N3.frac (-577682238844814830281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-577682238844814830281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292984875611317588295407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH5)) = N3.frac (13292984875611317588295407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292984875611317588295407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292984875611317588295407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH5)) = q11EdgeS000G017082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P06AtanDown ^ 2) 4 1 q11EdgeS000G017082P06AtanH5 q11EdgeS000G017082P06AtanH4 q11EdgeS000G017082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3936758763a7e75a : q11EdgeS000G017082P06AtanH3 = N3.frac (16070545360768030560432858815501611429162193779895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanH3_exact : hsum (-q11EdgeS000G017082P06AtanDown ^ 2) 3 3 = q11EdgeS000G017082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge8 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (-577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P06AtanH3 = N3.frac (16070545360768030560432858815501611429162193779895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3936758763a7e75a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P06AtanH4 = N3.frac (13292984875611317588295407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_99e502085a04c391
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-577682238844814830281 : Int) * (13292984875611317588295407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-853235695985934258239192053928826721866313263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH4) = N3.frac (-853235695985934258239192053928826721866313263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-853235695985934258239192053928826721866313263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070545360768030560432858815501611429162193779895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH4)) = N3.frac (16070545360768030560432858815501611429162193779895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070545360768030560432858815501611429162193779895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070545360768030560432858815501611429162193779895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH4)) = q11EdgeS000G017082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P06AtanDown ^ 2) 3 2 q11EdgeS000G017082P06AtanH4 q11EdgeS000G017082P06AtanH3 q11EdgeS000G017082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3e669531f496a17a : q11EdgeS000G017082P06AtanH2 = N3.frac (136000805644818265236191489538289727184130667943826814317377709358056720277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanH2_exact : hsum (-q11EdgeS000G017082P06AtanDown ^ 2) 2 4 = q11EdgeS000G017082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge8 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (-577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P06AtanH2 = N3.frac (136000805644818265236191489538289727184130667943826814317377709358056720277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e669531f496a17a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P06AtanH3 = N3.frac (16070545360768030560432858815501611429162193779895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3936758763a7e75a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-577682238844814830281 : Int) * (16070545360768030560432858815501611429162193779895 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-9283668623465628344483603782999706917118423119169091597193628295000495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH3) = N3.frac (-9283668623465628344483603782999706917118423119169091597193628295000495) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-9283668623465628344483603782999706917118423119169091597193628295000495 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136000805644818265236191489538289727184130667943826814317377709358056720277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH3)) = N3.frac (136000805644818265236191489538289727184130667943826814317377709358056720277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136000805644818265236191489538289727184130667943826814317377709358056720277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136000805644818265236191489538289727184130667943826814317377709358056720277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH3)) = q11EdgeS000G017082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P06AtanDown ^ 2) 2 3 q11EdgeS000G017082P06AtanH3 q11EdgeS000G017082P06AtanH2 q11EdgeS000G017082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ae61f7f7fc910436 : q11EdgeS000G017082P06AtanH1 = N3.frac (822119313079881590283771875551920659866325506511518440805646725767117190125844042038260047731658249) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanH1_exact : hsum (-q11EdgeS000G017082P06AtanDown ^ 2) 1 5 = q11EdgeS000G017082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge8 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (-577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P06AtanH1 = N3.frac (822119313079881590283771875551920659866325506511518440805646725767117190125844042038260047731658249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae61f7f7fc910436
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P06AtanH2 = N3.frac (136000805644818265236191489538289727184130667943826814317377709358056720277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e669531f496a17a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-577682238844814830281 : Int) * (136000805644818265236191489538289727184130667943826814317377709358056720277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-78565249889597146103827107785634751905244865264291874654764414812468099900856573526785246307837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH2) = N3.frac (-78565249889597146103827107785634751905244865264291874654764414812468099900856573526785246307837) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-78565249889597146103827107785634751905244865264291874654764414812468099900856573526785246307837 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822119313079881590283771875551920659866325506511518440805646725767117190125844042038260047731658249 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH2)) = N3.frac (822119313079881590283771875551920659866325506511518440805646725767117190125844042038260047731658249) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822119313079881590283771875551920659866325506511518440805646725767117190125844042038260047731658249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822119313079881590283771875551920659866325506511518440805646725767117190125844042038260047731658249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH2)) = q11EdgeS000G017082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P06AtanDown ^ 2) 1 4 q11EdgeS000G017082P06AtanH2 q11EdgeS000G017082P06AtanH1 q11EdgeS000G017082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5cc47b36a0703739 : q11EdgeS000G017082P06AtanH0 = N3.frac (994007895155000624598262067600745754241049086037615517487606016822976219573572006750296650783051052152067239514621242070437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanH0_exact : hsum (-q11EdgeS000G017082P06AtanDown ^ 2) 0 6 = q11EdgeS000G017082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge8 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (-577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P06AtanH0 = N3.frac (994007895155000624598262067600745754241049086037615517487606016822976219573572006750296650783051052152067239514621242070437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5cc47b36a0703739
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P06AtanH1 = N3.frac (822119313079881590283771875551920659866325506511518440805646725767117190125844042038260047731658249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae61f7f7fc910436
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-577682238844814830281 : Int) * (822119313079881590283771875551920659866325506511518440805646725767117190125844042038260047731658249 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-158307908459182419266813620413817375887644201635534952197835445173114902911853182116810229802012950755481694886542879323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH1) = N3.frac (-158307908459182419266813620413817375887644201635534952197835445173114902911853182116810229802012950755481694886542879323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-158307908459182419266813620413817375887644201635534952197835445173114902911853182116810229802012950755481694886542879323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994007895155000624598262067600745754241049086037615517487606016822976219573572006750296650783051052152067239514621242070437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH1)) = N3.frac (994007895155000624598262067600745754241049086037615517487606016822976219573572006750296650783051052152067239514621242070437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994007895155000624598262067600745754241049086037615517487606016822976219573572006750296650783051052152067239514621242070437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994007895155000624598262067600745754241049086037615517487606016822976219573572006750296650783051052152067239514621242070437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P06AtanDown ^ 2)) * q11EdgeS000G017082P06AtanH1)) = q11EdgeS000G017082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P06AtanDown ^ 2) 0 5 q11EdgeS000G017082P06AtanH1 q11EdgeS000G017082P06AtanH0 q11EdgeS000G017082P06AtanH1_exact hBridge33
theorem q11EdgeS000G017082P06AtanP0_exact : (q11EdgeS000G017082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G017082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d28aa9ed29898b12 : q11EdgeS000G017082P06AtanP1 = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanP1_exact : (q11EdgeS000G017082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G017082P06AtanP1 = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d28aa9ed29898b12
  have hBridge2 : q11EdgeS000G017082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge10 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (577682238844814830281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P06AtanP0 * (q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (577682238844814830281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (577682238844814830281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P06AtanP0 * (q11EdgeS000G017082P06AtanDown ^ 2)) = q11EdgeS000G017082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P06AtanDown ^ 2) 0 q11EdgeS000G017082P06AtanP0 q11EdgeS000G017082P06AtanP1 q11EdgeS000G017082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1be3ae377a2a5a8d : q11EdgeS000G017082P06AtanP2 = N3.frac (333716769076757688418348595218714834538961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanP2_exact : (q11EdgeS000G017082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G017082P06AtanP2 = N3.frac (333716769076757688418348595218714834538961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1be3ae377a2a5a8d
  have hBridge2 : q11EdgeS000G017082P06AtanP1 = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d28aa9ed29898b12
  have hBridge3 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge10 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (577682238844814830281 : Int) * (577682238844814830281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (333716769076757688418348595218714834538961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P06AtanP1 * (q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (333716769076757688418348595218714834538961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (333716769076757688418348595218714834538961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (333716769076757688418348595218714834538961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P06AtanP1 * (q11EdgeS000G017082P06AtanDown ^ 2)) = q11EdgeS000G017082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P06AtanDown ^ 2) 1 q11EdgeS000G017082P06AtanP1 q11EdgeS000G017082P06AtanP2 q11EdgeS000G017082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3fc406d0a8f0a1b3 : q11EdgeS000G017082P06AtanP3 = N3.frac (192782250300319450858723012353012332896260029690687334097078041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanP3_exact : (q11EdgeS000G017082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G017082P06AtanP3 = N3.frac (192782250300319450858723012353012332896260029690687334097078041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3fc406d0a8f0a1b3
  have hBridge2 : q11EdgeS000G017082P06AtanP2 = N3.frac (333716769076757688418348595218714834538961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1be3ae377a2a5a8d
  have hBridge3 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge10 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (333716769076757688418348595218714834538961 : Int) * (577682238844814830281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (192782250300319450858723012353012332896260029690687334097078041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P06AtanP2 * (q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (192782250300319450858723012353012332896260029690687334097078041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192782250300319450858723012353012332896260029690687334097078041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (192782250300319450858723012353012332896260029690687334097078041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P06AtanP2 * (q11EdgeS000G017082P06AtanDown ^ 2)) = q11EdgeS000G017082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P06AtanDown ^ 2) 2 q11EdgeS000G017082P06AtanP2 q11EdgeS000G017082P06AtanP3 q11EdgeS000G017082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_910e7d6608ac29de : q11EdgeS000G017082P06AtanP4 = N3.frac (111366881963030016555651769755485011898511696256516497082235793066995087585426959521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanP4_exact : (q11EdgeS000G017082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G017082P06AtanP4 = N3.frac (111366881963030016555651769755485011898511696256516497082235793066995087585426959521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_910e7d6608ac29de
  have hBridge2 : q11EdgeS000G017082P06AtanP3 = N3.frac (192782250300319450858723012353012332896260029690687334097078041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3fc406d0a8f0a1b3
  have hBridge3 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge10 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192782250300319450858723012353012332896260029690687334097078041 : Int) * (577682238844814830281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (111366881963030016555651769755485011898511696256516497082235793066995087585426959521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P06AtanP3 * (q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (111366881963030016555651769755485011898511696256516497082235793066995087585426959521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111366881963030016555651769755485011898511696256516497082235793066995087585426959521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (111366881963030016555651769755485011898511696256516497082235793066995087585426959521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P06AtanP3 * (q11EdgeS000G017082P06AtanDown ^ 2)) = q11EdgeS000G017082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P06AtanDown ^ 2) 3 q11EdgeS000G017082P06AtanP3 q11EdgeS000G017082P06AtanP4 q11EdgeS000G017082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aa1bb3b23257c921 : q11EdgeS000G017082P06AtanP5 = N3.frac (64334669705569406709567329453980864506306224758521096387828850505452269351272353542769894894655472055401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanP5_exact : (q11EdgeS000G017082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G017082P06AtanP5 = N3.frac (64334669705569406709567329453980864506306224758521096387828850505452269351272353542769894894655472055401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa1bb3b23257c921
  have hBridge2 : q11EdgeS000G017082P06AtanP4 = N3.frac (111366881963030016555651769755485011898511696256516497082235793066995087585426959521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_910e7d6608ac29de
  have hBridge3 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge10 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111366881963030016555651769755485011898511696256516497082235793066995087585426959521 : Int) * (577682238844814830281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (64334669705569406709567329453980864506306224758521096387828850505452269351272353542769894894655472055401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P06AtanP4 * (q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (64334669705569406709567329453980864506306224758521096387828850505452269351272353542769894894655472055401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64334669705569406709567329453980864506306224758521096387828850505452269351272353542769894894655472055401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (64334669705569406709567329453980864506306224758521096387828850505452269351272353542769894894655472055401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P06AtanP4 * (q11EdgeS000G017082P06AtanDown ^ 2)) = q11EdgeS000G017082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P06AtanDown ^ 2) 4 q11EdgeS000G017082P06AtanP4 q11EdgeS000G017082P06AtanP5 q11EdgeS000G017082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_77ba299c275bd835 : q11EdgeS000G017082P06AtanP6 = N3.frac (37164996030855019000809881460467969908785001479550226655118526574398770654860801339255992931411925165975080665889534044397681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanP6_exact : (q11EdgeS000G017082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G017082P06AtanP6 = N3.frac (37164996030855019000809881460467969908785001479550226655118526574398770654860801339255992931411925165975080665889534044397681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_77ba299c275bd835
  have hBridge2 : q11EdgeS000G017082P06AtanP5 = N3.frac (64334669705569406709567329453980864506306224758521096387828850505452269351272353542769894894655472055401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa1bb3b23257c921
  have hBridge3 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24035021091 : Int) * (24035021091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (577682238844814830281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P06AtanDown ^ 2) = (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanDown) := pow_two q11EdgeS000G017082P06AtanDown
  have hBridge10 : (q11EdgeS000G017082P06AtanDown ^ 2) = N3.frac (577682238844814830281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64334669705569406709567329453980864506306224758521096387828850505452269351272353542769894894655472055401 : Int) * (577682238844814830281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (37164996030855019000809881460467969908785001479550226655118526574398770654860801339255992931411925165975080665889534044397681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P06AtanP5 * (q11EdgeS000G017082P06AtanDown ^ 2)) = N3.frac (37164996030855019000809881460467969908785001479550226655118526574398770654860801339255992931411925165975080665889534044397681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37164996030855019000809881460467969908785001479550226655118526574398770654860801339255992931411925165975080665889534044397681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (37164996030855019000809881460467969908785001479550226655118526574398770654860801339255992931411925165975080665889534044397681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P06AtanP5 * (q11EdgeS000G017082P06AtanDown ^ 2)) = q11EdgeS000G017082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P06AtanDown ^ 2) 5 q11EdgeS000G017082P06AtanP5 q11EdgeS000G017082P06AtanP6 q11EdgeS000G017082P06AtanP5_exact hBridge19
def q11EdgeS000G017082P06AtanSeries : QI := ⟨((375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061 : Rat) / (5005 * 2 ^ 520)), ((375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G017082P06AtanShifted : QI := ⟨((375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061 : Rat) / (5005 * 2 ^ 520)), ((375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G017082P06AtanPositive : QI := ⟨((507535620688290906316648455961039608955135991700929475880397581414818191175054841308183661169171797670432797325398601064739499040733977063533091501016509220408311275758843673 : Rat) / (95462799072265625 * 2 ^ 520)), ((507535620688588917172912858983182105399428642647908140386175463847046035233342793822760169409006249781758006037469532517748176834107163822265695290414489607414209418172795111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G017082P06AtanValue : QI := ⟨((425769408087 : Rat) / 274877906944), ((851538816175 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a3255b58b7960c3f : q11EdgeS000G017082P06AtanSeries.lo = N3.frac (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46269ff3a4083ae7 : q11EdgeS000G017082P06AtanSeries.hi = N3.frac (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanSeries_exact : atser q11EdgeS000G017082P06AtanRatio = q11EdgeS000G017082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082P06AtanRatio q11EdgeS000G017082P06AtanDown q11EdgeS000G017082P06AtanUp q11EdgeS000G017082P06AtanH0 q11EdgeS000G017082P06AtanP6 q11EdgeS000G017082P06AtanSeries
    q11EdgeS000G017082P06AtanDown_exact q11EdgeS000G017082P06AtanUp_exact q11EdgeS000G017082P06AtanH0_exact q11EdgeS000G017082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P06AtanDown = N3.frac (24035021091) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082P06AtanUp = N3.frac (6008755273) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G017082P06AtanH0 = N3.frac (994007895155000624598262067600745754241049086037615517487606016822976219573572006750296650783051052152067239514621242070437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5cc47b36a0703739
  have hBridge7 : q11EdgeS000G017082P06AtanP6 = N3.frac (37164996030855019000809881460467969908785001479550226655118526574398770654860801339255992931411925165975080665889534044397681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_77ba299c275bd835
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24035021091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24035021091 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (24035021091 : Int) * (994007895155000624598262067600745754241049086037615517487606016822976219573572006750296650783051052152067239514621242070437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (23891000724670956726337402196729191970512317480880362582163489945438734250842250208450574372077293703804677040984070156039569802586767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanH0) = N3.frac (23891000724670956726337402196729191970512317480880362582163489945438734250842250208450574372077293703804677040984070156039569802586767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24035021091 : Int) * (37164996030855019000809881460467969908785001479550226655118526574398770654860801339255992931411925165975080665889534044397681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (893261463448531668447671246983557539487600856745455902849604169320518433334051241858178836354632537773124739385081275033260793226489971 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanP6) = N3.frac (893261463448531668447671246983557539487600856745455902849604169320518433334051241858178836354632537773124739385081275033260793226489971) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (893261463448531668447671246983557539487600856745455902849604169320518433334051241858178836354632537773124739385081275033260793226489971 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (893261463448531668447671246983557539487600856745455902849604169320518433334051241858178836354632537773124739385081275033260793226489971 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanP6) / (13 : Rat)) = N3.frac (893261463448531668447671246983557539487600856745455902849604169320518433334051241858178836354632537773124739385081275033260793226489971) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((23891000724670956726337402196729191970512317480880362582163489945438734250842250208450574372077293703804677040984070156039569802586767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (893261463448531668447671246983557539487600856745455902849604169320518433334051241858178836354632537773124739385081275033260793226489971 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanH0) - ((q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanP6) / (13 : Rat))) = N3.frac (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((23891000724670956726337402196729191970512317480880362582163489945438734250842250208450574372077293703804677040984070156039569802586767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (893261463448531668447671246983557539487600856745455902849604169320518433334051241858178836354632537773124739385081275033260793226489971 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (375471819222324967015076059805768380737003479062796763884150037323247943567668328341731527493198054997795333267736675511501456801023681406049464228267818687731 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanH0) + ((q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanP6) / (13 : Rat))) = N3.frac (375471819222324967015076059805768380737003479062796763884150037323247943567668328341731527493198054997795333267736675511501456801023681406049464228267818687731) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6008755273 : Int) * 1099511627776 - (24035021091 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082P06AtanUp - q11EdgeS000G017082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((375471819222324967015076059805768380737003479062796763884150037323247943567668328341731527493198054997795333267736675511501456801023681406049464228267818687731 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanH0) + ((q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P06AtanUp - q11EdgeS000G017082P06AtanDown)) = N3.frac (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082P06AtanSeries.lo = N3.frac (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3255b58b7960c3f
  have hBridge52 : q11EdgeS000G017082P06AtanSeries.hi = N3.frac (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46269ff3a4083ae7
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanH0) - ((q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanP6) / (13 : Rat))) = q11EdgeS000G017082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanH0) + ((q11EdgeS000G017082P06AtanDown * q11EdgeS000G017082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P06AtanUp - q11EdgeS000G017082P06AtanDown)) = q11EdgeS000G017082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7ad164e717dd6437 : q11EdgeS000G017082P06AtanShifted.lo = N3.frac (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_274bd8627a6a9bb0 : q11EdgeS000G017082P06AtanShifted.hi = N3.frac (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanShifted_exact : atanS q11EdgeS000G017082P06AtanReduced = q11EdgeS000G017082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082P06AtanReduced q11EdgeS000G017082P06AtanRatio q11EdgeS000G017082P06AtanIndex q11EdgeS000G017082P06AtanSeries q11EdgeS000G017082P06AtanShifted
    q11EdgeS000G017082P06AtanIndex_exact q11EdgeS000G017082P06AtanRatio_exact q11EdgeS000G017082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P06AtanSeries.lo = N3.frac (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3255b58b7960c3f
  have hBridge5 : q11EdgeS000G017082P06AtanSeries.hi = N3.frac (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46269ff3a4083ae7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082P06AtanSeries.lo) = N3.frac (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082P06AtanSeries.hi) = N3.frac (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082P06AtanShifted.lo = N3.frac (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad164e717dd6437
  have hBridge17 : q11EdgeS000G017082P06AtanShifted.hi = N3.frac (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_274bd8627a6a9bb0
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082P06AtanSeries.lo) = q11EdgeS000G017082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082P06AtanSeries.hi) = q11EdgeS000G017082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5c5e6b486627f24e : q11EdgeS000G017082P06AtanPositive.lo = N3.frac (507535620688290906316648455961039608955135991700929475880397581414818191175054841308183661169171797670432797325398601064739499040733977063533091501016509220408311275758843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4b88215613a5119 : q11EdgeS000G017082P06AtanPositive.hi = N3.frac (507535620688588917172912858983182105399428642647908140386175463847046035233342793822760169409006249781758006037469532517748176834107163822265695290414489607414209418172795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P06AtanPositive_exact : atanP q11EdgeS000G017082P06AtanMagnitude = q11EdgeS000G017082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082P06AtanMagnitude q11EdgeS000G017082P06AtanReduced q11EdgeS000G017082P06AtanShifted q11EdgeS000G017082P06AtanPositive
    q11EdgeS000G017082P06AtanReduced_exact q11EdgeS000G017082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P06AtanMagnitude = N3.frac (1757740945293801432489) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (1 : Int) * 38423732525000000000 < (1757740945293801432489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1719317212768801432488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082P06AtanShifted.lo = N3.frac (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad164e717dd6437
  have hBridge24 : q11EdgeS000G017082P06AtanShifted.hi = N3.frac (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_274bd8627a6a9bb0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (375471819237949318509407600923833274872118276423068497588188217933298024150593313894524454421900187043628110583391609301764096948615398524324302096225801018611 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507535620688290906316648455961039608955135991700929475880397581414818191175054841308183661169171797670432797325398601064739499040733977063533091501016509220408311275758843673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P06AtanShifted.hi) = N3.frac (507535620688290906316648455961039608955135991700929475880397581414818191175054841308183661169171797670432797325398601064739499040733977063533091501016509220408311275758843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (375471819222324967014388248478913011352298772202619424578744584663553942522474133131354728299530835541564535563743608457416150751697168824273853417483421410061 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507535620688588917172912858983182105399428642647908140386175463847046035233342793822760169409006249781758006037469532517748176834107163822265695290414489607414209418172795111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P06AtanShifted.lo) = N3.frac (507535620688588917172912858983182105399428642647908140386175463847046035233342793822760169409006249781758006037469532517748176834107163822265695290414489607414209418172795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082P06AtanPositive.lo = N3.frac (507535620688290906316648455961039608955135991700929475880397581414818191175054841308183661169171797670432797325398601064739499040733977063533091501016509220408311275758843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c5e6b486627f24e
  have hBridge46 : q11EdgeS000G017082P06AtanPositive.hi = N3.frac (507535620688588917172912858983182105399428642647908140386175463847046035233342793822760169409006249781758006037469532517748176834107163822265695290414489607414209418172795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4b88215613a5119
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (507535620688290906316648455961039608955135991700929475880397581414818191175054841308183661169171797670432797325398601064739499040733977063533091501016509220408311275758843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507535620688290906316648455961039608955135991700929475880397581414818191175054841308183661169171797670432797325398601064739499040733977063533091501016509220408311275758843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P06AtanShifted.hi) = q11EdgeS000G017082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (507535620688588917172912858983182105399428642647908140386175463847046035233342793822760169409006249781758006037469532517748176834107163822265695290414489607414209418172795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507535620688588917172912858983182105399428642647908140386175463847046035233342793822760169409006249781758006037469532517748176834107163822265695290414489607414209418172795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P06AtanShifted.lo) = q11EdgeS000G017082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082P06AtanValue_exact : atanI q11EdgeS000G017082P06AtanArgument = q11EdgeS000G017082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082P06AtanArgument q11EdgeS000G017082P06AtanMagnitude q11EdgeS000G017082P06AtanPositive q11EdgeS000G017082P06AtanValue
    q11EdgeS000G017082P06AtanMagnitude_exact q11EdgeS000G017082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P06AtanArgument = N3.frac (1757740945293801432489) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (0 : Int) * 38423732525000000000 ≤ (1757740945293801432489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757740945293801432489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P06AtanPositive.lo = N3.frac (507535620688290906316648455961039608955135991700929475880397581414818191175054841308183661169171797670432797325398601064739499040733977063533091501016509220408311275758843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c5e6b486627f24e
  have hBridge10 : q11EdgeS000G017082P06AtanPositive.hi = N3.frac (507535620688588917172912858983182105399428642647908140386175463847046035233342793822760169409006249781758006037469532517748176834107163822265695290414489607414209418172795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4b88215613a5119
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1703077632348 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (507535620688290906316648455961039608955135991700929475880397581414818191175054841308183661169171797670432797325398601064739499040733977063533091501016509220408311275758843673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66468788092638233185708240549168537554271707185707191772966493587375370241333485627884909884538773646278674098073283372854608671244467645513860303096805368901416527748661248 rfl
  have hInt13 : (507535620688290906316648455961039608955135991700929475880397581414818191175054841308183661169171797670432797325398601064739499040733977063533091501016509220408311275758843673 : Int) * 1099511627776 < ((1703077632348 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 261197611757765568002612048103274137582614161623203593654310972359047622778774437315930426357284232484525082983095479735168038708998660199124325308599732231098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G017082P06AtanPositive.lo) = N3.frac (1703077632348) 1099511627776 := root129_rdn_cert (1703077632348 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1703077632350 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (507535620688588917172912858983182105399428642647908140386175463847046035233342793822760169409006249781758006037469532517748176834107163822265695290414489607414209418172795111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66468789908427765518177988385230610044085118267230476502879850280228870253434504754724619331015963027521258886992693510088320217535915004714981095177773247319828135344603135 rfl
  have hInt17 : (507535620688588917172912858983182105399428642647908140386175463847046035233342793822760169409006249781758006037469532517748176834107163822265695290414489607414209418172795111 : Int) * 1099511627776 ≤ (1703077632350 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 261197609941976035670142300267212065092800750541680308924397615666194122766673418189090716910807043103282498194176069597934327162707212839923204516518764352680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G017082P06AtanPositive.hi) = N3.frac (1703077632350) 1099511627776 := root129_rup_cert (1703077632350 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082P06AtanValue.lo = N3.frac (425769408087) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G017082P06AtanValue.hi = N3.frac (851538816175) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703077632348 : Int) * 274877906944 = (425769408087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082P06AtanPositive.lo) = q11EdgeS000G017082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703077632350 : Int) * 549755813888 = (851538816175 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082P06AtanPositive.hi) = q11EdgeS000G017082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082P06 : EV := ⟨⟨((-483228615421 : Rat) / 549755813888), ((-120807153855 : Rat) / 137438953472)⟩, ⟨((187436266041 : Rat) / 549755813888), ((374872532083 : Rat) / 1099511627776)⟩, ⟨((425769408087 : Rat) / 274877906944), ((851538816175 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G017082P06AtU_exact : edge q11EdgeS000G017082P06U q11EdgeS000G017082Y = q11EdgeS000G017082P06 := by
  refine q11Edge082_exact q11EdgeS000G017082P06U q11EdgeS000G017082Y q11EdgeS000G017082P06LogArgument q11EdgeS000G017082P06AtanArgument q11EdgeS000G017082P06LogValue q11EdgeS000G017082P06AtanValue q11EdgeS000G017082P06
    q11EdgeS000G017082P06LogArgument_exact q11EdgeS000G017082P06AtanArgument_exact q11EdgeS000G017082P06LogValue_exact q11EdgeS000G017082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P06U = N3.frac (1757740945293801432489) (1250225225792208805000) := rfl
  have hBridge5 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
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
  have hInt17 : 0 < (1250225225792208805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250225225792208804999 rfl
  have hInt18 : (0 : Int) * 1250225225792208805000 ≤ (1757740945293801432489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757740945293801432489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082P06LogValue.lo = N3.frac (187436266041) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G017082P06LogValue.hi = N3.frac (374872532083) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (187436266041 : Int) * (549755813888 : Int) = (187436266041 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.lo) = N3.frac (187436266041) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (374872532083 : Int) * (1099511627776 : Int) = (374872532083 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.hi) = N3.frac (374872532083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082P06AtanValue.lo = N3.frac (425769408087) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G017082P06AtanValue.hi = N3.frac (851538816175) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((187436266041 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-362319547847 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.lo) - (1 : Rat)) = N3.frac (-362319547847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687318586548704321162014883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1757740945293801432489 : Int) * (-362319547847 : Int) * (687318586548704321162014883840000 : Int) = (-636863904531008497591215375801183 : Int) * 1250225225792208805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.lo) - (1 : Rat))) = N3.frac (-636863904531008497591215375801183) (687318586548704321162014883840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073935291482350501815648256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (425769408087 : Int) * (1073935291482350501815648256 : Int) = (51123905792695187280234375 : Int) * 250045045158441761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082P06AtanValue.lo) = N3.frac (51123905792695187280234375) (1073935291482350501815648256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687318586548704321162014883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073935291482350501815648256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687318586548704321162014883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-636863904531008497591215375801183 : Int) * 1073935291482350501815648256 + (51123905792695187280234375 : Int) * 687318586548704321162014883840000) * (687318586548704321162014883840000 : Int) = (-604144604823683577731865375801183 : Int) * 687318586548704321162014883840000 * 1073935291482350501815648256 := rfl
  have hBridge57 : ((q11EdgeS000G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P06AtanValue.lo)) = N3.frac (-604144604823683577731865375801183) (687318586548704321162014883840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((374872532083 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724639095693 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.hi) - (1 : Rat)) = N3.frac (-724639095693) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1757740945293801432489 : Int) * (-724639095693 : Int) * (1374637173097408642324029767680000 : Int) = (-1273727809060259254237136950169877 : Int) * 1250225225792208805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1273727809060259254237136950169877) (1374637173097408642324029767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (851538816175 : Int) * (2147870582964701003631296512 : Int) = (102247811585510448724609375 : Int) * 250045045158441761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082P06AtanValue.hi) = N3.frac (102247811585510448724609375) (2147870582964701003631296512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147870582964701003631296512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374637173097408642324029767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1273727809060259254237136950169877 : Int) * 2147870582964701003631296512 + (102247811585510448724609375 : Int) * 1374637173097408642324029767680000) * (1374637173097408642324029767680000 : Int) = (-1208289209645532567053386950169877 : Int) * 1374637173097408642324029767680000 * 2147870582964701003631296512 := rfl
  have hBridge77 : ((q11EdgeS000G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P06AtanValue.hi)) = N3.frac (-1208289209645532567053386950169877) (1374637173097408642324029767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687318586548704321162014883840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-966457230842 : Int) * 687318586548704321162014883840000 ≤ (-604144604823683577731865375801183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321696164957598861142014916820992 rfl
  have hInt80 : (-604144604823683577731865375801183 : Int) * 1099511627776 < ((-966457230842 : Int)+1) * 687318586548704321162014883840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365622421591105460019999967019007 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P06AtanValue.lo))) = N3.frac (-966457230842) 1099511627776 := root129_rdn_cert (-966457230842 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374637173097408642324029767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-966457230840 : Int)-1) * 1374637173097408642324029767680000 < (-1208289209645532567053386950169877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285906446173886428787701027176447 rfl
  have hInt84 : (-1208289209645532567053386950169877 : Int) * 1099511627776 ≤ (-966457230840 : Int) * 1374637173097408642324029767680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88730726923522213536328740503552 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P06AtanValue.hi))) = N3.frac (-966457230840) 1099511627776 := root129_rup_cert (-966457230840 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082P06.g.lo = N3.frac (-483228615421) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-966457230842 : Int) * 549755813888 = (-483228615421 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P06AtanValue.lo))) = q11EdgeS000G017082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082P06.g.hi = N3.frac (-120807153855) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-966457230840 : Int) * 137438953472 = (-120807153855 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P06AtanValue.hi))) = q11EdgeS000G017082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082P06.l.lo = N3.frac (187436266041) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (187436266041 : Int) * 549755813888 = (187436266041 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.lo) = q11EdgeS000G017082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082P06.l.hi = N3.frac (374872532083) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (374872532083 : Int) * 1099511627776 = (374872532083 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P06LogValue.hi) = q11EdgeS000G017082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082P06.a.lo = N3.frac (425769408087) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (425769408087 : Int) * 274877906944 = (425769408087 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G017082P06AtanValue.lo = q11EdgeS000G017082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082P06.a.hi = N3.frac (851538816175) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851538816175 : Int) * 549755813888 = (851538816175 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G017082P06AtanValue.hi = q11EdgeS000G017082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082P06_exact : edge (q11EdgeS000G017082X - pinnedEdge 6) q11EdgeS000G017082Y = q11EdgeS000G017082P06 := by
  rw [q11EdgeS000G017082P06U_exact]
  exact q11EdgeS000G017082P06AtU_exact

end Li2Lean.P0.Q11Data
end
