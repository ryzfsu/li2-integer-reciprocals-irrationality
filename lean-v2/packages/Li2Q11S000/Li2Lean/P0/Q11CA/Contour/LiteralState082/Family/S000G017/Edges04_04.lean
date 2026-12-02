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
def q11EdgeS000G017082P04U : Rat := ((2070297251741853633739 : Rat) / 1250225225792208805000)
def q11EdgeS000G017082P04LogArgument : Rat := ((4287607093791024821574396916869758359120121 : Rat) / 1563063115207179488583807040719528025000000)
def q11EdgeS000G017082P04AtanArgument : Rat := ((2070297251741853633739 : Rat) / 38423732525000000000)
theorem q11EdgeS000G017082P04U_exact : q11EdgeS000G017082X - pinnedEdge 4 = q11EdgeS000G017082P04U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 32 - (24 : Int) * 1250225225792208805000) * (1250225225792208805000 : Int) = (2070297251741853633739 : Int) * 1250225225792208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G017082X - pinnedEdge 4) = N3.frac (2070297251741853633739) (1250225225792208805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082P04U = N3.frac (2070297251741853633739) (1250225225792208805000) := rfl
  have hInt9 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2070297251741853633739 : Int) * 1250225225792208805000 = (2070297251741853633739 : Int) * 1250225225792208805000 := rfl
  have hBridge12 : (q11EdgeS000G017082X - pinnedEdge 4) = q11EdgeS000G017082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082P04LogArgument_exact : q11EdgeS000G017082P04U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082P04LogArgument := by
  have hBridge1 : q11EdgeS000G017082P04U = N3.frac (2070297251741853633739) (1250225225792208805000) := rfl
  have hInt2 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070297251741853633739 : Int) * (2070297251741853633739 : Int) * (1563063115207179488583807040719528025000000 : Int) = (4286130710569872078698771916869758359120121 : Int) * 1250225225792208805000 * 1250225225792208805000 := rfl
  have hBridge6 : (q11EdgeS000G017082P04U * q11EdgeS000G017082P04U) = N3.frac (4286130710569872078698771916869758359120121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04U ^ 2) = (q11EdgeS000G017082P04U * q11EdgeS000G017082P04U) := pow_two q11EdgeS000G017082P04U
  have hBridge8 : (q11EdgeS000G017082P04U ^ 2) = N3.frac (4286130710569872078698771916869758359120121) (1563063115207179488583807040719528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4286130710569872078698771916869758359120121 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 1563063115207179488583807040719528025000000) * (1563063115207179488583807040719528025000000 : Int) = (4287607093791024821574396916869758359120121 : Int) * 1563063115207179488583807040719528025000000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082P04U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (4287607093791024821574396916869758359120121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082P04LogArgument = N3.frac (4287607093791024821574396916869758359120121) (1563063115207179488583807040719528025000000) := rfl
  have hInt23 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4287607093791024821574396916869758359120121 : Int) * 1563063115207179488583807040719528025000000 = (4287607093791024821574396916869758359120121 : Int) * 1563063115207179488583807040719528025000000 := rfl
  have hBridge26 : ((q11EdgeS000G017082P04U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082P04AtanArgument_exact : q11EdgeS000G017082P04U / q11EdgeS000G017082Y = q11EdgeS000G017082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G017082P04U = N3.frac (2070297251741853633739) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2070297251741853633739 : Int) * 250045045158441761 * (38423732525000000000 : Int) = (2070297251741853633739 : Int) * 1250225225792208805000 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082P04U / q11EdgeS000G017082Y) = N3.frac (2070297251741853633739) (38423732525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082P04AtanArgument = N3.frac (2070297251741853633739) (38423732525000000000) := rfl
  have hInt10 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2070297251741853633739 : Int) * 38423732525000000000 = (2070297251741853633739 : Int) * 38423732525000000000 := rfl
  have hBridge13 : (q11EdgeS000G017082P04U / q11EdgeS000G017082Y) = q11EdgeS000G017082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082P04LogK : Int := 2
def q11EdgeS000G017082P04LogDown : Rat := ((377006037783 : Rat) / 549755813888)
def q11EdgeS000G017082P04LogUp : Rat := ((754012075567 : Rat) / 1099511627776)
def q11EdgeS000G017082P04LogY : Rat := ((-172749776105 : Rat) / 926761851671)
theorem q11EdgeS000G017082P04LogK_exact : logRed q11EdgeS000G017082P04LogArgument = q11EdgeS000G017082P04LogK := by
  have hBridge1 : q11EdgeS000G017082P04LogArgument = N3.frac (4287607093791024821574396916869758359120121) (1563063115207179488583807040719528025000000) := rfl
  have hInt2 : (1563063115207179488583807040719528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (385775450911249399543895518723719287126281 : Int) * 4287607093791024821574396916869758359120121 + (-1058212905061267591691505554378135496771751 : Int) * 1563063115207179488583807040719528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082P04LogArgument.num = (4287607093791024821574396916869758359120121 : Int) ∧ q11EdgeS000G017082P04LogArgument.den = (1563063115207179488583807040719528025000000 : Nat) := N3.canonical hInt2 (385775450911249399543895518723719287126281) (-1058212905061267591691505554378135496771751) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4287607093791024821574396916869758359120121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4287607093791024821574396916869758359120121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4287607093791024821574396916869758359120121 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (4287607093791024821574396916869758359120121 : Int) * 1 * (3126126230414358977167614081439056050000000 : Int) = (4287607093791024821574396916869758359120121 : Int) * 1563063115207179488583807040719528025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082P04LogArgument / pow2z (1 : Int)) = N3.frac (4287607093791024821574396916869758359120121) (3126126230414358977167614081439056050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3126126230414358977167614081439056050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126126230414358977167614081439056049999999 rfl
  have hInt41 : (4 : Int) * 3126126230414358977167614081439056050000000 < (4287607093791024821574396916869758359120121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358316359715638556052734424853050877360362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G017082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G017082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4287607093791024821574396916869758359120121 : Int) - (Nat.log2 1563063115207179488583807040719528025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G017082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G017082P04LogDown_exact : rdn (q11EdgeS000G017082P04LogArgument / pow2z q11EdgeS000G017082P04LogK) = q11EdgeS000G017082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G017082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P04LogArgument = N3.frac (4287607093791024821574396916869758359120121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6252252460828717954335228162878112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4287607093791024821574396916869758359120121 : Int) * 1 * (6252252460828717954335228162878112100000000 : Int) = (4287607093791024821574396916869758359120121 : Int) * 1563063115207179488583807040719528025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P04LogArgument / pow2z q11EdgeS000G017082P04LogK) = N3.frac (4287607093791024821574396916869758359120121) (6252252460828717954335228162878112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6252252460828717954335228162878112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754012075566 : Int) * 6252252460828717954335228162878112100000000 ≤ (4287607093791024821574396916869758359120121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6001667181370122309081351231328067224080896 rfl
  have hInt18 : (4287607093791024821574396916869758359120121 : Int) * 1099511627776 < ((754012075566 : Int)+1) * 6252252460828717954335228162878112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250585279458595645253876931550044875919103 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082P04LogArgument / pow2z q11EdgeS000G017082P04LogK)) = N3.frac (754012075566) 1099511627776 := root129_rdn_cert (754012075566 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P04LogDown = N3.frac (377006037783) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754012075566 : Int) * 549755813888 = (377006037783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082P04LogArgument / pow2z q11EdgeS000G017082P04LogK)) = q11EdgeS000G017082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P04LogUp_exact : rup (q11EdgeS000G017082P04LogArgument / pow2z q11EdgeS000G017082P04LogK) = q11EdgeS000G017082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G017082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P04LogArgument = N3.frac (4287607093791024821574396916869758359120121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6252252460828717954335228162878112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4287607093791024821574396916869758359120121 : Int) * 1 * (6252252460828717954335228162878112100000000 : Int) = (4287607093791024821574396916869758359120121 : Int) * 1563063115207179488583807040719528025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P04LogArgument / pow2z q11EdgeS000G017082P04LogK) = N3.frac (4287607093791024821574396916869758359120121) (6252252460828717954335228162878112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6252252460828717954335228162878112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754012075567 : Int)-1) * 6252252460828717954335228162878112100000000 < (4287607093791024821574396916869758359120121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6001667181370122309081351231328067224080895 rfl
  have hInt18 : (4287607093791024821574396916869758359120121 : Int) * 1099511627776 ≤ (754012075567 : Int) * 6252252460828717954335228162878112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250585279458595645253876931550044875919104 rfl
  have hBridge19 : (rup (q11EdgeS000G017082P04LogArgument / pow2z q11EdgeS000G017082P04LogK)) = N3.frac (754012075567) 1099511627776 := root129_rup_cert (754012075567 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P04LogUp = N3.frac (754012075567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754012075567 : Int) * 1099511627776 = (754012075567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082P04LogArgument / pow2z q11EdgeS000G017082P04LogK)) = q11EdgeS000G017082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P04LogY_exact : logCoordinate q11EdgeS000G017082P04LogDown = q11EdgeS000G017082P04LogY := by
  have hBridge1 : q11EdgeS000G017082P04LogDown = N3.frac (377006037783) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((377006037783 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-172749776105 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082P04LogDown - (1 : Rat)) = N3.frac (-172749776105) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((377006037783 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926761851671 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082P04LogDown + (1 : Rat)) = N3.frac (926761851671) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-172749776105 : Int) * 549755813888 * (926761851671 : Int) = (-172749776105 : Int) * 549755813888 * (926761851671 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082P04LogDown - (1 : Rat)) / (q11EdgeS000G017082P04LogDown + (1 : Rat))) = N3.frac (-172749776105) (926761851671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082P04LogDown = ((q11EdgeS000G017082P04LogDown - (1 : Rat)) / (q11EdgeS000G017082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082P04LogDown = N3.frac (-172749776105) (926761851671) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt23 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-172749776105 : Int) * 926761851671 = (-172749776105 : Int) * 926761851671 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082P04LogDown = q11EdgeS000G017082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082P04LogH0 : Rat := ((327734404424040937556460828379400871162651787059597905486498025237225904200398262653993543560109195199788156481684931947068 : Rat) / 323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293)
def q11EdgeS000G017082P04LogH1 : Rat := ((128393821846956197575959856752775259341060102667358714661192273814671249343536249755123726492701831 : Rat) / 377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773)
def q11EdgeS000G017082P04LogH2 : Rat := ((450278459454910108150230727929507840202739671014276134563630223576889624928 : Rat) / 2195392269374179867883709701179292902507824516020493220391427369593937950265)
def q11EdgeS000G017082P04LogH3 : Rat := ((75060810290479433493187534736519059482584202106319 : Rat) / 511217637566270102928052736875263075140920463042133)
def q11EdgeS000G017082P04LogH4 : Rat := ((9716345193138215321153876 : Rat) / 85029865441553399943731859)
def q11EdgeS000G017082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P04LogP1 : Rat := ((29842485144327628971025 : Rat) / 858887529712660605492241)
def q11EdgeS000G017082P04LogP2 : Rat := ((890573919589415226137222478647854900289550625 : Rat) / 737687788695916454441634540945545562973911202081)
def q11EdgeS000G017082P04LogP3 : Rat := ((26576938965272752282544243525492272955489412559303784445828395640625 : Rat) / 633590842532230842102080721841065772729530884854399197804163743028553521)
def q11EdgeS000G017082P04LogP4 : Rat := ((793121906252854217066005217971021031536279819295305638169698580367081082492464564437890625 : Rat) / 544183273591071084304004030791645473199403331059766490582278904671429630248052458582858418730561)
def q11EdgeS000G017082P04LogP5 : Rat := ((23668728704991612394433021125333344240204112463178028488170863162408926581144882298023930994822435912990244140625 : Rat) / 467392227565583981317379267126516232435571191285000215338431273043354955593723350036478666848667767660918745143755077201)
def q11EdgeS000G017082P04LogP6 : Rat := ((706333684763833112756559983985842214685704244843635745987732159332812807033088974566463010223216002553962716664291609493656504150390625 : Rat) / 401437355740702139054922418291187287327465149765838435188550114498067949476200058179738325566900110239503921079785406429538735647193509561497441)
theorem q11EdgeS000G017082P04LogH6_exact : hsum (q11EdgeS000G017082P04LogY ^ 2) 6 0 = q11EdgeS000G017082P04LogH6 := by
  have hBridge1 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt2 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge6 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge8 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082P04LogH5_exact : hsum (q11EdgeS000G017082P04LogY ^ 2) 5 1 = q11EdgeS000G017082P04LogH5 := by
  have hBridge1 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt2 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge6 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge8 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29842485144327628971025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 858887529712660605492241 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH6)) = q11EdgeS000G017082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P04LogY ^ 2) 5 0 q11EdgeS000G017082P04LogH6 q11EdgeS000G017082P04LogH5 q11EdgeS000G017082P04LogH6_exact hBridge32
theorem q11EdgeS000G017082P04LogH4_exact : hsum (q11EdgeS000G017082P04LogY ^ 2) 4 2 = q11EdgeS000G017082P04LogH4 := by
  have hBridge1 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt2 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge6 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge8 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P04LogH4 = N3.frac (9716345193138215321153876) (85029865441553399943731859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9447762826839266660414651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29842485144327628971025 : Int) * (1 : Int) * (9447762826839266660414651 : Int) = (29842485144327628971025 : Int) * 858887529712660605492241 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH5) = N3.frac (29842485144327628971025) (9447762826839266660414651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9447762826839266660414651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85029865441553399943731859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9447762826839266660414651 + (29842485144327628971025 : Int) * 9) * (85029865441553399943731859 : Int) = (9716345193138215321153876 : Int) * 9 * 9447762826839266660414651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH5)) = N3.frac (9716345193138215321153876) (85029865441553399943731859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85029865441553399943731859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85029865441553399943731859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9716345193138215321153876 : Int) * 85029865441553399943731859 = (9716345193138215321153876 : Int) * 85029865441553399943731859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH5)) = q11EdgeS000G017082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P04LogY ^ 2) 4 1 q11EdgeS000G017082P04LogH5 q11EdgeS000G017082P04LogH4 q11EdgeS000G017082P04LogH5_exact hBridge32
theorem q11EdgeS000G017082P04LogH3_exact : hsum (q11EdgeS000G017082P04LogY ^ 2) 3 3 = q11EdgeS000G017082P04LogH3 := by
  have hBridge1 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt2 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge6 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge8 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P04LogH3 = N3.frac (75060810290479433493187534736519059482584202106319) (511217637566270102928052736875263075140920463042133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P04LogH4 = N3.frac (9716345193138215321153876) (85029865441553399943731859) := rfl
  have hInt19 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85029865441553399943731859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73031091080895728989721819553609010734417209006019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29842485144327628971025 : Int) * (9716345193138215321153876 : Int) * (73031091080895728989721819553609010734417209006019 : Int) = (289959887083386357637959311844292678309570442900 : Int) * 858887529712660605492241 * 85029865441553399943731859 := rfl
  have hBridge23 : ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH4) = N3.frac (289959887083386357637959311844292678309570442900) (73031091080895728989721819553609010734417209006019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73031091080895728989721819553609010734417209006019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (511217637566270102928052736875263075140920463042133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73031091080895728989721819553609010734417209006019 + (289959887083386357637959311844292678309570442900 : Int) * 7) * (511217637566270102928052736875263075140920463042133 : Int) = (75060810290479433493187534736519059482584202106319 : Int) * 7 * 73031091080895728989721819553609010734417209006019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH4)) = N3.frac (75060810290479433493187534736519059482584202106319) (511217637566270102928052736875263075140920463042133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (511217637566270102928052736875263075140920463042133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (511217637566270102928052736875263075140920463042133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75060810290479433493187534736519059482584202106319 : Int) * 511217637566270102928052736875263075140920463042133 = (75060810290479433493187534736519059482584202106319 : Int) * 511217637566270102928052736875263075140920463042133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH4)) = q11EdgeS000G017082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P04LogY ^ 2) 3 2 q11EdgeS000G017082P04LogH4 q11EdgeS000G017082P04LogH3 q11EdgeS000G017082P04LogH4_exact hBridge32
theorem q11EdgeS000G017082P04LogH2_exact : hsum (q11EdgeS000G017082P04LogY ^ 2) 2 4 = q11EdgeS000G017082P04LogH2 := by
  have hBridge1 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt2 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge6 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge8 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P04LogH2 = N3.frac (450278459454910108150230727929507840202739671014276134563630223576889624928) (2195392269374179867883709701179292902507824516020493220391427369593937950265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P04LogH3 = N3.frac (75060810290479433493187534736519059482584202106319) (511217637566270102928052736875263075140920463042133) := rfl
  have hInt19 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (511217637566270102928052736875263075140920463042133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (439078453874835973576741940235858580501564903204098644078285473918787590053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29842485144327628971025 : Int) * (75060810290479433493187534736519059482584202106319 : Int) * (439078453874835973576741940235858580501564903204098644078285473918787590053 : Int) = (2240001116014826914697757538729851940234953562035498097068949931620406975 : Int) * 858887529712660605492241 * 511217637566270102928052736875263075140920463042133 := rfl
  have hBridge23 : ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH3) = N3.frac (2240001116014826914697757538729851940234953562035498097068949931620406975) (439078453874835973576741940235858580501564903204098644078285473918787590053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (439078453874835973576741940235858580501564903204098644078285473918787590053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2195392269374179867883709701179292902507824516020493220391427369593937950265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 439078453874835973576741940235858580501564903204098644078285473918787590053 + (2240001116014826914697757538729851940234953562035498097068949931620406975 : Int) * 5) * (2195392269374179867883709701179292902507824516020493220391427369593937950265 : Int) = (450278459454910108150230727929507840202739671014276134563630223576889624928 : Int) * 5 * 439078453874835973576741940235858580501564903204098644078285473918787590053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH3)) = N3.frac (450278459454910108150230727929507840202739671014276134563630223576889624928) (2195392269374179867883709701179292902507824516020493220391427369593937950265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2195392269374179867883709701179292902507824516020493220391427369593937950265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2195392269374179867883709701179292902507824516020493220391427369593937950265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (450278459454910108150230727929507840202739671014276134563630223576889624928 : Int) * 2195392269374179867883709701179292902507824516020493220391427369593937950265 = (450278459454910108150230727929507840202739671014276134563630223576889624928 : Int) * 2195392269374179867883709701179292902507824516020493220391427369593937950265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH3)) = q11EdgeS000G017082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P04LogY ^ 2) 2 3 q11EdgeS000G017082P04LogH3 q11EdgeS000G017082P04LogH2 q11EdgeS000G017082P04LogH3_exact hBridge32
theorem q11EdgeS000G017082P04LogH1_exact : hsum (q11EdgeS000G017082P04LogY ^ 2) 1 5 = q11EdgeS000G017082P04LogH1 := by
  have hBridge1 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt2 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge6 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge8 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P04LogH1 = N3.frac (128393821846956197575959856752775259341060102667358714661192273814671249343536249755123726492701831) (377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P04LogH2 = N3.frac (450278459454910108150230727929507840202739671014276134563630223576889624928) (2195392269374179867883709701179292902507824516020493220391427369593937950265) := rfl
  have hInt19 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2195392269374179867883709701179292902507824516020493220391427369593937950265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29842485144327628971025 : Int) * (450278459454910108150230727929507840202739671014276134563630223576889624928 : Int) * (377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 : Int) = (2687485647418777101734925639905155031997933192552655336685846835571004756236131822483431765942240 : Int) * 858887529712660605492241 * 2195392269374179867883709701179292902507824516020493220391427369593937950265 := rfl
  have hBridge23 : ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH2) = N3.frac (2687485647418777101734925639905155031997933192552655336685846835571004756236131822483431765942240) (377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 + (2687485647418777101734925639905155031997933192552655336685846835571004756236131822483431765942240 : Int) * 3) * (377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 : Int) = (128393821846956197575959856752775259341060102667358714661192273814671249343536249755123726492701831 : Int) * 3 * 377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH2)) = N3.frac (128393821846956197575959856752775259341060102667358714661192273814671249343536249755123726492701831) (377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128393821846956197575959856752775259341060102667358714661192273814671249343536249755123726492701831 : Int) * 377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 = (128393821846956197575959856752775259341060102667358714661192273814671249343536249755123726492701831 : Int) * 377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH2)) = q11EdgeS000G017082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P04LogY ^ 2) 1 4 q11EdgeS000G017082P04LogH2 q11EdgeS000G017082P04LogH1 q11EdgeS000G017082P04LogH2_exact hBridge32
theorem q11EdgeS000G017082P04LogH0_exact : hsum (q11EdgeS000G017082P04LogY ^ 2) 0 6 = q11EdgeS000G017082P04LogH0 := by
  have hBridge1 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt2 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge6 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge8 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P04LogH0 = N3.frac (327734404424040937556460828379400871162651787059597905486498025237225904200398262653993543560109195199788156481684931947068) (323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P04LogH1 = N3.frac (128393821846956197575959856752775259341060102667358714661192273814671249343536249755123726492701831) (377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773) := rfl
  have hInt19 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29842485144327628971025 : Int) * (128393821846956197575959856752775259341060102667358714661192273814671249343536249755123726492701831 : Int) * (323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 : Int) = (3831590721091238503516996260725122084800951499092756256965153018180919973947981078713827433982432210771466097062663446775 : Int) * 858887529712660605492241 * 377119008598612261422674793338610312927186508424418177973519280937300733761900353797920884180278773 := rfl
  have hBridge23 : ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH1) = N3.frac (3831590721091238503516996260725122084800951499092756256965153018180919973947981078713827433982432210771466097062663446775) (323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 + (3831590721091238503516996260725122084800951499092756256965153018180919973947981078713827433982432210771466097062663446775 : Int) * 1) * (323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 : Int) = (327734404424040937556460828379400871162651787059597905486498025237225904200398262653993543560109195199788156481684931947068 : Int) * 1 * 323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH1)) = N3.frac (327734404424040937556460828379400871162651787059597905486498025237225904200398262653993543560109195199788156481684931947068) (323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (327734404424040937556460828379400871162651787059597905486498025237225904200398262653993543560109195199788156481684931947068 : Int) * 323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 = (327734404424040937556460828379400871162651787059597905486498025237225904200398262653993543560109195199788156481684931947068 : Int) * 323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P04LogY ^ 2) * q11EdgeS000G017082P04LogH1)) = q11EdgeS000G017082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P04LogY ^ 2) 0 5 q11EdgeS000G017082P04LogH1 q11EdgeS000G017082P04LogH0 q11EdgeS000G017082P04LogH1_exact hBridge32
theorem q11EdgeS000G017082P04LogP0_exact : (q11EdgeS000G017082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P04LogP0 := by
  have hBridge1 : q11EdgeS000G017082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082P04LogP1_exact : (q11EdgeS000G017082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P04LogP1 := by
  have hBridge1 : q11EdgeS000G017082P04LogP1 = N3.frac (29842485144327628971025) (858887529712660605492241) := rfl
  have hBridge2 : q11EdgeS000G017082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt4 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge8 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge10 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29842485144327628971025 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 1 * 858887529712660605492241 := rfl
  have hBridge15 : (q11EdgeS000G017082P04LogP0 * (q11EdgeS000G017082P04LogY ^ 2)) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29842485144327628971025 : Int) * 858887529712660605492241 = (29842485144327628971025 : Int) * 858887529712660605492241 := rfl
  have hBridge19 : (q11EdgeS000G017082P04LogP0 * (q11EdgeS000G017082P04LogY ^ 2)) = q11EdgeS000G017082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P04LogY ^ 2) 0 q11EdgeS000G017082P04LogP0 q11EdgeS000G017082P04LogP1 q11EdgeS000G017082P04LogP0_exact hBridge19
theorem q11EdgeS000G017082P04LogP2_exact : (q11EdgeS000G017082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P04LogP2 := by
  have hBridge1 : q11EdgeS000G017082P04LogP2 = N3.frac (890573919589415226137222478647854900289550625) (737687788695916454441634540945545562973911202081) := rfl
  have hBridge2 : q11EdgeS000G017082P04LogP1 = N3.frac (29842485144327628971025) (858887529712660605492241) := rfl
  have hBridge3 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt4 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge8 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge10 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge9.trans hBridge8
  have hInt11 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737687788695916454441634540945545562973911202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29842485144327628971025 : Int) * (29842485144327628971025 : Int) * (737687788695916454441634540945545562973911202081 : Int) = (890573919589415226137222478647854900289550625 : Int) * 858887529712660605492241 * 858887529712660605492241 := rfl
  have hBridge15 : (q11EdgeS000G017082P04LogP1 * (q11EdgeS000G017082P04LogY ^ 2)) = N3.frac (890573919589415226137222478647854900289550625) (737687788695916454441634540945545562973911202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737687788695916454441634540945545562973911202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737687788695916454441634540945545562973911202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (890573919589415226137222478647854900289550625 : Int) * 737687788695916454441634540945545562973911202081 = (890573919589415226137222478647854900289550625 : Int) * 737687788695916454441634540945545562973911202081 := rfl
  have hBridge19 : (q11EdgeS000G017082P04LogP1 * (q11EdgeS000G017082P04LogY ^ 2)) = q11EdgeS000G017082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P04LogY ^ 2) 1 q11EdgeS000G017082P04LogP1 q11EdgeS000G017082P04LogP2 q11EdgeS000G017082P04LogP1_exact hBridge19
theorem q11EdgeS000G017082P04LogP3_exact : (q11EdgeS000G017082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P04LogP3 := by
  have hBridge1 : q11EdgeS000G017082P04LogP3 = N3.frac (26576938965272752282544243525492272955489412559303784445828395640625) (633590842532230842102080721841065772729530884854399197804163743028553521) := rfl
  have hBridge2 : q11EdgeS000G017082P04LogP2 = N3.frac (890573919589415226137222478647854900289550625) (737687788695916454441634540945545562973911202081) := rfl
  have hBridge3 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt4 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge8 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge10 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge9.trans hBridge8
  have hInt11 : (737687788695916454441634540945545562973911202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633590842532230842102080721841065772729530884854399197804163743028553521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (890573919589415226137222478647854900289550625 : Int) * (29842485144327628971025 : Int) * (633590842532230842102080721841065772729530884854399197804163743028553521 : Int) = (26576938965272752282544243525492272955489412559303784445828395640625 : Int) * 737687788695916454441634540945545562973911202081 * 858887529712660605492241 := rfl
  have hBridge15 : (q11EdgeS000G017082P04LogP2 * (q11EdgeS000G017082P04LogY ^ 2)) = N3.frac (26576938965272752282544243525492272955489412559303784445828395640625) (633590842532230842102080721841065772729530884854399197804163743028553521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633590842532230842102080721841065772729530884854399197804163743028553521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633590842532230842102080721841065772729530884854399197804163743028553521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26576938965272752282544243525492272955489412559303784445828395640625 : Int) * 633590842532230842102080721841065772729530884854399197804163743028553521 = (26576938965272752282544243525492272955489412559303784445828395640625 : Int) * 633590842532230842102080721841065772729530884854399197804163743028553521 := rfl
  have hBridge19 : (q11EdgeS000G017082P04LogP2 * (q11EdgeS000G017082P04LogY ^ 2)) = q11EdgeS000G017082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P04LogY ^ 2) 2 q11EdgeS000G017082P04LogP2 q11EdgeS000G017082P04LogP3 q11EdgeS000G017082P04LogP2_exact hBridge19
theorem q11EdgeS000G017082P04LogP4_exact : (q11EdgeS000G017082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P04LogP4 := by
  have hBridge1 : q11EdgeS000G017082P04LogP4 = N3.frac (793121906252854217066005217971021031536279819295305638169698580367081082492464564437890625) (544183273591071084304004030791645473199403331059766490582278904671429630248052458582858418730561) := rfl
  have hBridge2 : q11EdgeS000G017082P04LogP3 = N3.frac (26576938965272752282544243525492272955489412559303784445828395640625) (633590842532230842102080721841065772729530884854399197804163743028553521) := rfl
  have hBridge3 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt4 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge8 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge10 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge9.trans hBridge8
  have hInt11 : (633590842532230842102080721841065772729530884854399197804163743028553521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (544183273591071084304004030791645473199403331059766490582278904671429630248052458582858418730561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26576938965272752282544243525492272955489412559303784445828395640625 : Int) * (29842485144327628971025 : Int) * (544183273591071084304004030791645473199403331059766490582278904671429630248052458582858418730561 : Int) = (793121906252854217066005217971021031536279819295305638169698580367081082492464564437890625 : Int) * 633590842532230842102080721841065772729530884854399197804163743028553521 * 858887529712660605492241 := rfl
  have hBridge15 : (q11EdgeS000G017082P04LogP3 * (q11EdgeS000G017082P04LogY ^ 2)) = N3.frac (793121906252854217066005217971021031536279819295305638169698580367081082492464564437890625) (544183273591071084304004030791645473199403331059766490582278904671429630248052458582858418730561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (544183273591071084304004030791645473199403331059766490582278904671429630248052458582858418730561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (544183273591071084304004030791645473199403331059766490582278904671429630248052458582858418730561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (793121906252854217066005217971021031536279819295305638169698580367081082492464564437890625 : Int) * 544183273591071084304004030791645473199403331059766490582278904671429630248052458582858418730561 = (793121906252854217066005217971021031536279819295305638169698580367081082492464564437890625 : Int) * 544183273591071084304004030791645473199403331059766490582278904671429630248052458582858418730561 := rfl
  have hBridge19 : (q11EdgeS000G017082P04LogP3 * (q11EdgeS000G017082P04LogY ^ 2)) = q11EdgeS000G017082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P04LogY ^ 2) 3 q11EdgeS000G017082P04LogP3 q11EdgeS000G017082P04LogP4 q11EdgeS000G017082P04LogP3_exact hBridge19
theorem q11EdgeS000G017082P04LogP5_exact : (q11EdgeS000G017082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P04LogP5 := by
  have hBridge1 : q11EdgeS000G017082P04LogP5 = N3.frac (23668728704991612394433021125333344240204112463178028488170863162408926581144882298023930994822435912990244140625) (467392227565583981317379267126516232435571191285000215338431273043354955593723350036478666848667767660918745143755077201) := rfl
  have hBridge2 : q11EdgeS000G017082P04LogP4 = N3.frac (793121906252854217066005217971021031536279819295305638169698580367081082492464564437890625) (544183273591071084304004030791645473199403331059766490582278904671429630248052458582858418730561) := rfl
  have hBridge3 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt4 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge8 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge10 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge9.trans hBridge8
  have hInt11 : (544183273591071084304004030791645473199403331059766490582278904671429630248052458582858418730561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (467392227565583981317379267126516232435571191285000215338431273043354955593723350036478666848667767660918745143755077201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (793121906252854217066005217971021031536279819295305638169698580367081082492464564437890625 : Int) * (29842485144327628971025 : Int) * (467392227565583981317379267126516232435571191285000215338431273043354955593723350036478666848667767660918745143755077201 : Int) = (23668728704991612394433021125333344240204112463178028488170863162408926581144882298023930994822435912990244140625 : Int) * 544183273591071084304004030791645473199403331059766490582278904671429630248052458582858418730561 * 858887529712660605492241 := rfl
  have hBridge15 : (q11EdgeS000G017082P04LogP4 * (q11EdgeS000G017082P04LogY ^ 2)) = N3.frac (23668728704991612394433021125333344240204112463178028488170863162408926581144882298023930994822435912990244140625) (467392227565583981317379267126516232435571191285000215338431273043354955593723350036478666848667767660918745143755077201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (467392227565583981317379267126516232435571191285000215338431273043354955593723350036478666848667767660918745143755077201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (467392227565583981317379267126516232435571191285000215338431273043354955593723350036478666848667767660918745143755077201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23668728704991612394433021125333344240204112463178028488170863162408926581144882298023930994822435912990244140625 : Int) * 467392227565583981317379267126516232435571191285000215338431273043354955593723350036478666848667767660918745143755077201 = (23668728704991612394433021125333344240204112463178028488170863162408926581144882298023930994822435912990244140625 : Int) * 467392227565583981317379267126516232435571191285000215338431273043354955593723350036478666848667767660918745143755077201 := rfl
  have hBridge19 : (q11EdgeS000G017082P04LogP4 * (q11EdgeS000G017082P04LogY ^ 2)) = q11EdgeS000G017082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P04LogY ^ 2) 4 q11EdgeS000G017082P04LogP4 q11EdgeS000G017082P04LogP5 q11EdgeS000G017082P04LogP4_exact hBridge19
theorem q11EdgeS000G017082P04LogP6_exact : (q11EdgeS000G017082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P04LogP6 := by
  have hBridge1 : q11EdgeS000G017082P04LogP6 = N3.frac (706333684763833112756559983985842214685704244843635745987732159332812807033088974566463010223216002553962716664291609493656504150390625) (401437355740702139054922418291187287327465149765838435188550114498067949476200058179738325566900110239503921079785406429538735647193509561497441) := rfl
  have hBridge2 : q11EdgeS000G017082P04LogP5 = N3.frac (23668728704991612394433021125333344240204112463178028488170863162408926581144882298023930994822435912990244140625) (467392227565583981317379267126516232435571191285000215338431273043354955593723350036478666848667767660918745143755077201) := rfl
  have hBridge3 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hInt4 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge8 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge10 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge9.trans hBridge8
  have hInt11 : (467392227565583981317379267126516232435571191285000215338431273043354955593723350036478666848667767660918745143755077201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (401437355740702139054922418291187287327465149765838435188550114498067949476200058179738325566900110239503921079785406429538735647193509561497441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23668728704991612394433021125333344240204112463178028488170863162408926581144882298023930994822435912990244140625 : Int) * (29842485144327628971025 : Int) * (401437355740702139054922418291187287327465149765838435188550114498067949476200058179738325566900110239503921079785406429538735647193509561497441 : Int) = (706333684763833112756559983985842214685704244843635745987732159332812807033088974566463010223216002553962716664291609493656504150390625 : Int) * 467392227565583981317379267126516232435571191285000215338431273043354955593723350036478666848667767660918745143755077201 * 858887529712660605492241 := rfl
  have hBridge15 : (q11EdgeS000G017082P04LogP5 * (q11EdgeS000G017082P04LogY ^ 2)) = N3.frac (706333684763833112756559983985842214685704244843635745987732159332812807033088974566463010223216002553962716664291609493656504150390625) (401437355740702139054922418291187287327465149765838435188550114498067949476200058179738325566900110239503921079785406429538735647193509561497441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (401437355740702139054922418291187287327465149765838435188550114498067949476200058179738325566900110239503921079785406429538735647193509561497441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (401437355740702139054922418291187287327465149765838435188550114498067949476200058179738325566900110239503921079785406429538735647193509561497441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (706333684763833112756559983985842214685704244843635745987732159332812807033088974566463010223216002553962716664291609493656504150390625 : Int) * 401437355740702139054922418291187287327465149765838435188550114498067949476200058179738325566900110239503921079785406429538735647193509561497441 = (706333684763833112756559983985842214685704244843635745987732159332812807033088974566463010223216002553962716664291609493656504150390625 : Int) * 401437355740702139054922418291187287327465149765838435188550114498067949476200058179738325566900110239503921079785406429538735647193509561497441 := rfl
  have hBridge19 : (q11EdgeS000G017082P04LogP5 * (q11EdgeS000G017082P04LogY ^ 2)) = q11EdgeS000G017082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P04LogY ^ 2) 5 q11EdgeS000G017082P04LogP5 q11EdgeS000G017082P04LogP6 q11EdgeS000G017082P04LogP5_exact hBridge19
def q11EdgeS000G017082P04LogPositive : QI := ⟨((1109496686779 : Rat) / 1099511627776), ((1109496688275 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G017082P04LogPositive_exact : logPos q11EdgeS000G017082P04LogArgument q11EdgeS000G017082P04LogK = q11EdgeS000G017082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082P04LogArgument q11EdgeS000G017082P04LogK q11EdgeS000G017082P04LogDown q11EdgeS000G017082P04LogUp q11EdgeS000G017082P04LogY q11EdgeS000G017082P04LogH0 q11EdgeS000G017082P04LogP6 q11EdgeS000G017082P04LogPositive
    q11EdgeS000G017082P04LogDown_exact q11EdgeS000G017082P04LogUp_exact q11EdgeS000G017082P04LogY_exact q11EdgeS000G017082P04LogH0_exact q11EdgeS000G017082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P04LogDown = N3.frac (377006037783) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G017082P04LogUp = N3.frac (754012075567) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G017082P04LogY = N3.frac (-172749776105) (926761851671) := rfl
  have hBridge7 : q11EdgeS000G017082P04LogH0 = N3.frac (327734404424040937556460828379400871162651787059597905486498025237225904200398262653993543560109195199788156481684931947068) (323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293) := rfl
  have hBridge8 : q11EdgeS000G017082P04LogP6 = N3.frac (706333684763833112756559983985842214685704244843635745987732159332812807033088974566463010223216002553962716664291609493656504150390625) (401437355740702139054922418291187287327465149765838435188550114498067949476200058179738325566900110239503921079785406429538735647193509561497441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (377006037783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377006037782 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926761851671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926761851670 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-172749776105 : Int) * 1 < (0 : Int) * 926761851671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172749776104 rfl
  have hBridge16 : q11EdgeS000G017082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G017082P04LogY) = N3.frac (172749776105) (926761851671) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-172749776105) (926761851671))
  have hInt18 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-172749776105 : Int) * (327734404424040937556460828379400871162651787059597905486498025237225904200398262653993543560109195199788156481684931947068 : Int) * (300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603 : Int) = (-56616044986158593442232893898744330487390047252623674464119484960255414461924978925308367734124428080115144775641776527008158711210140 : Int) * 926761851671 * 323902813702949699052943832118675749077850835560505149229532872219044984226450281575279716126126762989016690384622268500293 := rfl
  have hBridge22 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogH0) = N3.frac (-56616044986158593442232893898744330487390047252623674464119484960255414461924978925308367734124428080115144775641776527008158711210140) (300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-56616044986158593442232893898744330487390047252623674464119484960255414461924978925308367734124428080115144775641776527008158711210140 : Int) * (300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603 : Int) = (-113232089972317186884465787797488660974780094505247348928238969920510828923849957850616735468248856160230289551283553054016317422420280 : Int) * 1 * 300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogH0)) = N3.frac (-113232089972317186884465787797488660974780094505247348928238969920510828923849957850616735468248856160230289551283553054016317422420280) (300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (401437355740702139054922418291187287327465149765838435188550114498067949476200058179738325566900110239503921079785406429538735647193509561497441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372036827136163056132210426342789930064657115131709760255161828130008515608541240463492220336625386953056681192366972989962627438813231495666411668688073911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172749776105 : Int) * (706333684763833112756559983985842214685704244843635745987732159332812807033088974566463010223216002553962716664291609493656504150390625 : Int) * (372036827136163056132210426342789930064657115131709760255161828130008515608541240463492220336625386953056681192366972989962627438813231495666411668688073911 : Int) = (122018985898371820030280956603556628076812751240986175853555382601451598594842689682900524457824890514250167484273927988459253509756983717041015625 : Int) * 926761851671 * 401437355740702139054922418291187287327465149765838435188550114498067949476200058179738325566900110239503921079785406429538735647193509561497441 := rfl
  have hBridge32 : ((-q11EdgeS000G017082P04LogY) * q11EdgeS000G017082P04LogP6) = N3.frac (122018985898371820030280956603556628076812751240986175853555382601451598594842689682900524457824890514250167484273927988459253509756983717041015625) (372036827136163056132210426342789930064657115131709760255161828130008515608541240463492220336625386953056681192366972989962627438813231495666411668688073911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926761851671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-172749776105 : Int) * (-172749776105 : Int) * (858887529712660605492241 : Int) = (29842485144327628971025 : Int) * 926761851671 * 926761851671 := rfl
  have hBridge37 : (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) = N3.frac (29842485144327628971025) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G017082P04LogY ^ 2) = (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogY) := pow_two q11EdgeS000G017082P04LogY
  have hBridge39 : (q11EdgeS000G017082P04LogY ^ 2) = N3.frac (29842485144327628971025) (858887529712660605492241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 858887529712660605492241 - (29842485144327628971025 : Int) * 1) * (858887529712660605492241 : Int) = (829045044568332976521216 : Int) * 1 * 858887529712660605492241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G017082P04LogY ^ 2)) = N3.frac (829045044568332976521216) (858887529712660605492241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (372036827136163056132210426342789930064657115131709760255161828130008515608541240463492220336625386953056681192366972989962627438813231495666411668688073911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (858887529712660605492241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (359110217885394150236231836121066121595893537332803289830116676868360374970677642875214148461619454612478910281140408178957788491492351974638987897666011136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (829045044568332976521216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (122018985898371820030280956603556628076812751240986175853555382601451598594842689682900524457824890514250167484273927988459253509756983717041015625 : Int) * 858887529712660605492241 * (359110217885394150236231836121066121595893537332803289830116676868360374970677642875214148461619454612478910281140408178957788491492351974638987897666011136 : Int) = (122018985898371820030280956603556628076812751240986175853555382601451598594842689682900524457824890514250167484273927988459253509756983717041015625 : Int) * 372036827136163056132210426342789930064657115131709760255161828130008515608541240463492220336625386953056681192366972989962627438813231495666411668688073911 * (829045044568332976521216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G017082P04LogY) * q11EdgeS000G017082P04LogP6) / ((1 : Rat) - (q11EdgeS000G017082P04LogY ^ 2))) = N3.frac (122018985898371820030280956603556628076812751240986175853555382601451598594842689682900524457824890514250167484273927988459253509756983717041015625) (359110217885394150236231836121066121595893537332803289830116676868360374970677642875214148461619454612478910281140408178957788491492351974638987897666011136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (359110217885394150236231836121066121595893537332803289830116676868360374970677642875214148461619454612478910281140408178957788491492351974638987897666011136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (179555108942697075118115918060533060797946768666401644915058338434180187485338821437607074230809727306239455140570204089478894245746175987319493948833005568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (122018985898371820030280956603556628076812751240986175853555382601451598594842689682900524457824890514250167484273927988459253509756983717041015625 : Int) * (179555108942697075118115918060533060797946768666401644915058338434180187485338821437607074230809727306239455140570204089478894245746175987319493948833005568 : Int) = (122018985898371820030280956603556628076812751240986175853555382601451598594842689682900524457824890514250167484273927988459253509756983717041015625 : Int) * 1 * 359110217885394150236231836121066121595893537332803289830116676868360374970677642875214148461619454612478910281140408178957788491492351974638987897666011136 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G017082P04LogY) * q11EdgeS000G017082P04LogP6) / ((1 : Rat) - (q11EdgeS000G017082P04LogY ^ 2)))) = N3.frac (122018985898371820030280956603556628076812751240986175853555382601451598594842689682900524457824890514250167484273927988459253509756983717041015625) (179555108942697075118115918060533060797946768666401644915058338434180187485338821437607074230809727306239455140570204089478894245746175987319493948833005568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G017082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G017082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G017082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G017082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((754012075567 : Int) * 549755813888 - (377006037783 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G017082P04LogUp - q11EdgeS000G017082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754012075566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (377006037783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (754012075566 : Int) = (1 : Int) * 1099511627776 * (377006037783 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G017082P04LogUp - q11EdgeS000G017082P04LogDown) / q11EdgeS000G017082P04LogDown) = N3.frac (1) (754012075566) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (179555108942697075118115918060533060797946768666401644915058338434180187485338821437607074230809727306239455140570204089478894245746175987319493948833005568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-113232089972317186884465787797488660974780094505247348928238969920510828923849957850616735468248856160230289551283553054016317422420280 : Int) * 179555108942697075118115918060533060797946768666401644915058338434180187485338821437607074230809727306239455140570204089478894245746175987319493948833005568 - (122018985898371820030280956603556628076812751240986175853555382601451598594842689682900524457824890514250167484273927988459253509756983717041015625 : Int) * 300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603) * (41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208 : Int) = (-15645750541130584361569444328006823351362011487432850302910254093905967231056830399453693485833302131999128004647625791630038895332950634243739198102722719455 : Int) * 300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603 * 179555108942697075118115918060533060797946768666401644915058338434180187485338821437607074230809727306239455140570204089478894245746175987319493948833005568 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P04LogY) * q11EdgeS000G017082P04LogP6) / ((1 : Rat) - (q11EdgeS000G017082P04LogY ^ 2))))) = N3.frac (-15645750541130584361569444328006823351362011487432850302910254093905967231056830399453693485833302131999128004647625791630038895332950634243739198102722719455) (41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G017082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19777884562379371811048878227225845834887363224954023349465597237727939276272424579661957811029933456297547405944689342818081174262698484931375075426304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15645750541130584361569444328006823351362011487432850302910254093905967231056830399453693485833302131999128004647625791630038895332950634243739198102722719455 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208) * (19777884562379371811048878227225845834887363224954023349465597237727939276272424579661957811029933456297547405944689342818081174262698484931375075426304000000000000000000000 : Int) = (19957494617718945671273327342231905253045421253060022779688799215750302670348569008575119845999068265475214108187946616908245073202106472968821377983350869865597951642112661 : Int) * 41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P04LogY) * q11EdgeS000G017082P04LogP6) / ((1 : Rat) - (q11EdgeS000G017082P04LogY ^ 2))))) + ((q11EdgeS000G017082P04LogK : Rat) * L2.lo)) = N3.frac (19957494617718945671273327342231905253045421253060022779688799215750302670348569008575119845999068265475214108187946616908245073202106472968821377983350869865597951642112661) (19777884562379371811048878227225845834887363224954023349465597237727939276272424579661957811029933456297547405944689342818081174262698484931375075426304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (179555108942697075118115918060533060797946768666401644915058338434180187485338821437607074230809727306239455140570204089478894245746175987319493948833005568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-113232089972317186884465787797488660974780094505247348928238969920510828923849957850616735468248856160230289551283553054016317422420280 : Int) * 179555108942697075118115918060533060797946768666401644915058338434180187485338821437607074230809727306239455140570204089478894245746175987319493948833005568 + (122018985898371820030280956603556628076812751240986175853555382601451598594842689682900524457824890514250167484273927988459253509756983717041015625 : Int) * 300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603) * (41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208 : Int) = (-15645750484757812876521663474017021400518849315945359229574640849563380469186191848636370852333259832484028587064048413895484164664775512736012720829773500705 : Int) * 300180771388792615248878420917862500235832011097188285256092063656085164292950050528125564496816477848970458616376634739232076886039603 * 179555108942697075118115918060533060797946768666401644915058338434180187485338821437607074230809727306239455140570204089478894245746175987319493948833005568 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P04LogY) * q11EdgeS000G017082P04LogP6) / ((1 : Rat) - (q11EdgeS000G017082P04LogY ^ 2))))) = N3.frac (-15645750484757812876521663474017021400518849315945359229574640849563380469186191848636370852333259832484028587064048413895484164664775512736012720829773500705) (41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754012075566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15645750484757812876521663474017021400518849315945359229574640849563380469186191848636370852333259832484028587064048413895484164664775512736012720829773500705 : Int) * 754012075566 + (1 : Int) * 41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208) * (41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208 : Int) = (-15645750484702804168425539024591091001861896068340551089840781318353599801531022313829799868637053034502359660409104987888979244932571171045145622639018365217 : Int) * 41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208 * 754012075566 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P04LogY) * q11EdgeS000G017082P04LogP6) / ((1 : Rat) - (q11EdgeS000G017082P04LogY ^ 2))))) + ((q11EdgeS000G017082P04LogUp - q11EdgeS000G017082P04LogDown) / q11EdgeS000G017082P04LogDown)) = N3.frac (-15645750484702804168425539024591091001861896068340551089840781318353599801531022313829799868637053034502359660409104987888979244932571171045145622639018365217) (41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G017082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19777884562379371811048878227225845834887363224954023349465597237727939276272424579661957811029933456297547405944689342818081174262698484931375075426304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15645750484702804168425539024591091001861896068340551089840781318353599801531022313829799868637053034502359660409104987888979244932571171045145622639018365217 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208) * (19777884562379371811048878227225845834887363224954023349465597237727939276272424579661957811029933456297547405944689342818081174262698484931375075426304000000000000000000000 : Int) = (19957494644625808022322206852990905267448137400118636312307381074707710139848426452375323581262165853537950053190099487924052357879289098495217568915261903278598824351559019 : Int) * 41477230165763024352284777071983137044325703561938779975378476178295623309113267752087234147317047007741314137471717144669624570767366653070803102180424286208 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P04LogY) * q11EdgeS000G017082P04LogP6) / ((1 : Rat) - (q11EdgeS000G017082P04LogY ^ 2))))) + ((q11EdgeS000G017082P04LogUp - q11EdgeS000G017082P04LogDown) / q11EdgeS000G017082P04LogDown)) + ((q11EdgeS000G017082P04LogK : Rat) * L2.hi)) = N3.frac (19957494644625808022322206852990905267448137400118636312307381074707710139848426452375323581262165853537950053190099487924052357879289098495217568915261903278598824351559019) (19777884562379371811048878227225845834887363224954023349465597237727939276272424579661957811029933456297547405944689342818081174262698484931375075426304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19777884562379371811048878227225845834887363224954023349465597237727939276272424579661957811029933456297547405944689342818081174262698484931375075426304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109496686779 : Int) * 19777884562379371811048878227225845834887363224954023349465597237727939276272424579661957811029933456297547405944689342818081174262698484931375075426304000000000000000000000 ≤ (19957494617718945671273327342231905253045421253060022779688799215750302670348569008575119845999068265475214108187946616908245073202106472968821377983350869865597951642112661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1471433882165930737382907294409716473633906689387660920844461416076439394592585082527438197024726996530400112684863093242667526791233232635974167234334153590624087688871936 rfl
  have hInt115 : (19957494617718945671273327342231905253045421253060022779688799215750302670348569008575119845999068265475214108187946616908245073202106472968821377983350869865597951642112661 : Int) * 1099511627776 < ((1109496686779 : Int)+1) * 19777884562379371811048878227225845834887363224954023349465597237727939276272424579661957811029933456297547405944689342818081174262698484931375075426304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18306450680213441073665970932816129361253456535566362428621135821651499881679839497134519614005206459767147293259826249575413647471465252295400908191969846409375912311128063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P04LogY) * q11EdgeS000G017082P04LogP6) / ((1 : Rat) - (q11EdgeS000G017082P04LogY ^ 2))))) + ((q11EdgeS000G017082P04LogK : Rat) * L2.lo))) = N3.frac (1109496686779) 1099511627776 := root129_rdn_cert (1109496686779 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19777884562379371811048878227225845834887363224954023349465597237727939276272424579661957811029933456297547405944689342818081174262698484931375075426304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109496688275 : Int)-1) * 19777884562379371811048878227225845834887363224954023349465597237727939276272424579661957811029933456297547405944689342818081174262698484931375075426304000000000000000000000 < (19957494644625808022322206852990905267448137400118636312307381074707710139848426452375323581262165853537950053190099487924052357879289098495217568915261903278598824351559019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17942035071528925034832568669708068565121045114281364956739724055496552000030286767464311382072515129079743260356333782339003282210323006861827135252768587262564664023711743 rfl
  have hInt119 : (19957494644625808022322206852990905267448137400118636312307381074707710139848426452375323581262165853537950053190099487924052357879289098495217568915261903278598824351559019 : Int) * 1099511627776 ≤ (1109496688275 : Int) * 19777884562379371811048878227225845834887363224954023349465597237727939276272424579661957811029933456297547405944689342818081174262698484931375075426304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1835849490850446776216309557517777269766318110672658392725873182231387276242137812197646428957418327217804145588355560479077892052375478069547940173535412737435335976288256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P04LogY) * q11EdgeS000G017082P04LogP6) / ((1 : Rat) - (q11EdgeS000G017082P04LogY ^ 2))))) + ((q11EdgeS000G017082P04LogUp - q11EdgeS000G017082P04LogDown) / q11EdgeS000G017082P04LogDown)) + ((q11EdgeS000G017082P04LogK : Rat) * L2.hi))) = N3.frac (1109496688275) 1099511627776 := root129_rup_cert (1109496688275 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G017082P04LogPositive.lo = N3.frac (1109496686779) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G017082P04LogPositive.hi = N3.frac (1109496688275) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109496686779 : Int) * 1099511627776 = (1109496686779 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P04LogY) * q11EdgeS000G017082P04LogP6) / ((1 : Rat) - (q11EdgeS000G017082P04LogY ^ 2))))) + ((q11EdgeS000G017082P04LogK : Rat) * L2.lo))) = q11EdgeS000G017082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109496688275 : Int) * 1099511627776 = (1109496688275 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G017082P04LogY * q11EdgeS000G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P04LogY) * q11EdgeS000G017082P04LogP6) / ((1 : Rat) - (q11EdgeS000G017082P04LogY ^ 2))))) + ((q11EdgeS000G017082P04LogUp - q11EdgeS000G017082P04LogDown) / q11EdgeS000G017082P04LogDown)) + ((q11EdgeS000G017082P04LogK : Rat) * L2.hi))) = q11EdgeS000G017082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G017082P04LogValue : QI := ⟨((1109496686779 : Rat) / 1099511627776), ((1109496688275 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G017082P04LogValue_exact : logI q11EdgeS000G017082P04LogArgument = q11EdgeS000G017082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082P04LogArgument q11EdgeS000G017082P04LogK q11EdgeS000G017082P04LogPositive q11EdgeS000G017082P04LogValue q11EdgeS000G017082P04LogK_exact q11EdgeS000G017082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P04LogArgument = N3.frac (4287607093791024821574396916869758359120121) (1563063115207179488583807040719528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt7 : (0 : Int) * 1563063115207179488583807040719528025000000 < (4287607093791024821574396916869758359120121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4287607093791024821574396916869758359120120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P04LogPositive.lo = N3.frac (1109496686779) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G017082P04LogPositive.hi = N3.frac (1109496688275) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G017082P04LogValue.lo = N3.frac (1109496686779) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G017082P04LogValue.hi = N3.frac (1109496688275) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109496686779 : Int) * 1099511627776 = (1109496686779 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G017082P04LogPositive.lo = q11EdgeS000G017082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109496688275 : Int) * 1099511627776 = (1109496688275 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G017082P04LogPositive.hi = q11EdgeS000G017082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082P04AtanMagnitude : Rat := ((2070297251741853633739 : Rat) / 38423732525000000000)
def q11EdgeS000G017082P04AtanReduced : Rat := ((38423732525000000000 : Rat) / 2070297251741853633739)
def q11EdgeS000G017082P04AtanRatio : Rat := ((38423732525000000000 : Rat) / 2070297251741853633739)
def q11EdgeS000G017082P04AtanDown : Rat := ((20406412971 : Rat) / 1099511627776)
def q11EdgeS000G017082P04AtanUp : Rat := ((5101603243 : Rat) / 274877906944)
def q11EdgeS000G017082P04AtanIndex : Nat := 0
theorem q11EdgeS000G017082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082P04AtanArgument = q11EdgeS000G017082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082P04AtanArgument = N3.frac (2070297251741853633739) (38423732525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (0 : Int) * 38423732525000000000 ≤ (2070297251741853633739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070297251741853633739 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082P04AtanMagnitude = N3.frac (2070297251741853633739) (38423732525000000000) := rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2070297251741853633739 : Int) * 38423732525000000000 = (2070297251741853633739 : Int) * 38423732525000000000 := rfl
  have hBridge11 : q11EdgeS000G017082P04AtanArgument = q11EdgeS000G017082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082P04AtanMagnitude = q11EdgeS000G017082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G017082P04AtanMagnitude = N3.frac (2070297251741853633739) (38423732525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (1 : Int) * 38423732525000000000 < (2070297251741853633739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031873519216853633738 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2070297251741853633739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2070297251741853633739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38423732525000000000 * (2070297251741853633739 : Int) = (38423732525000000000 : Int) * 1 * (2070297251741853633739 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082P04AtanMagnitude) = N3.frac (38423732525000000000) (2070297251741853633739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082P04AtanReduced = N3.frac (38423732525000000000) (2070297251741853633739) := rfl
  have hInt14 : (2070297251741853633739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2070297251741853633739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38423732525000000000 : Int) * 2070297251741853633739 = (38423732525000000000 : Int) * 2070297251741853633739 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082P04AtanMagnitude) = q11EdgeS000G017082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082P04AtanIndex_exact : atIdx q11EdgeS000G017082P04AtanReduced = q11EdgeS000G017082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G017082P04AtanReduced = N3.frac (38423732525000000000) (2070297251741853633739) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2070297251741853633739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2070297251741853633738 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38423732525000000000 : Int) * 8 < (1 : Int) * 2070297251741853633739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1762907391541853633738 rfl
  have hBridge13 : q11EdgeS000G017082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082P04AtanIndex]
theorem q11EdgeS000G017082P04AtanRatio_exact : (q11EdgeS000G017082P04AtanReduced - (q11EdgeS000G017082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082P04AtanReduced * ((q11EdgeS000G017082P04AtanIndex : Rat) / 4)) = q11EdgeS000G017082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G017082P04AtanReduced = N3.frac (38423732525000000000) (2070297251741853633739) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2070297251741853633739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2070297251741853633739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38423732525000000000 : Int) * 1 - (0 : Int) * 2070297251741853633739) * (2070297251741853633739 : Int) = (38423732525000000000 : Int) * 2070297251741853633739 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082P04AtanReduced - ((q11EdgeS000G017082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (38423732525000000000) (2070297251741853633739) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2070297251741853633739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38423732525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2070297251741853633739 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082P04AtanReduced * ((q11EdgeS000G017082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082P04AtanReduced * ((q11EdgeS000G017082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2070297251741853633739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2070297251741853633739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38423732525000000000 : Int) * 1 * (2070297251741853633739 : Int) = (38423732525000000000 : Int) * 2070297251741853633739 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P04AtanReduced - ((q11EdgeS000G017082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P04AtanReduced * ((q11EdgeS000G017082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38423732525000000000) (2070297251741853633739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082P04AtanRatio = N3.frac (38423732525000000000) (2070297251741853633739) := rfl
  have hInt35 : (2070297251741853633739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2070297251741853633739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38423732525000000000 : Int) * 2070297251741853633739 = (38423732525000000000 : Int) * 2070297251741853633739 := rfl
  have hBridge38 : ((q11EdgeS000G017082P04AtanReduced - ((q11EdgeS000G017082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P04AtanReduced * ((q11EdgeS000G017082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082P04AtanDown_exact : rdn q11EdgeS000G017082P04AtanRatio = q11EdgeS000G017082P04AtanDown := by
  have hBridge1 : q11EdgeS000G017082P04AtanRatio = N3.frac (38423732525000000000) (2070297251741853633739) := rfl
  have hInt2 : 0 < (2070297251741853633739 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20406412971 : Int) * 2070297251741853633739 ≤ (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2021770279284987171431 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 < ((20406412971 : Int)+1) * 2070297251741853633739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48526972456866462307 rfl
  have hBridge5 : (rdn q11EdgeS000G017082P04AtanRatio) = N3.frac (20406412971) 1099511627776 := root129_rdn_cert (20406412971 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20406412971 : Int) * 1099511627776 = (20406412971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082P04AtanRatio) = q11EdgeS000G017082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082P04AtanUp_exact : rup q11EdgeS000G017082P04AtanRatio = q11EdgeS000G017082P04AtanUp := by
  have hBridge1 : q11EdgeS000G017082P04AtanRatio = N3.frac (38423732525000000000) (2070297251741853633739) := rfl
  have hInt2 : 0 < (2070297251741853633739 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20406412972 : Int)-1) * 2070297251741853633739 < (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2021770279284987171430 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 ≤ (20406412972 : Int) * 2070297251741853633739 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48526972456866462308 rfl
  have hBridge5 : (rup q11EdgeS000G017082P04AtanRatio) = N3.frac (20406412972) 1099511627776 := root129_rup_cert (20406412972 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P04AtanUp = N3.frac (5101603243) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20406412972 : Int) * 274877906944 = (5101603243 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082P04AtanRatio) = q11EdgeS000G017082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082P04AtanH0 : Rat := ((142007439689750697508148051808045501853481671775814264840703773244228125202920449219644703072341484585170795288472105387011 : Rat) / (55 * 2 ^ 400))
def q11EdgeS000G017082P04AtanH1 : Rat := ((117455013084304148897528892693263282803973060389878628397153795941413692259525259267054340317969327 : Rat) / (165 * 2 ^ 320))
def q11EdgeS000G017082P04AtanH2 : Rat := ((19430537128450876831545430914043061873776449318831642258092280431259604211 : Rat) / (55 * 2 ^ 240))
def q11EdgeS000G017082P04AtanH3 : Rat := ((16072212161615285004828120282677698110469175946455 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G017082P04AtanH4 : Rat := ((13294436220547833948346367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G017082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P04AtanP1 : Rat := ((416421690342997046841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082P04AtanP2 : Rat := ((173407024188118919938723736721647148079281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082P04AtanP3 : Rat := ((72210446129765455759868680066644119360927806633313208338601321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082P04AtanP4 : Rat := ((30069996037778860164725419125032647717666853216354846392708375358591719087461476961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082P04AtanP5 : Rat := ((12521798578659096635547357523524330027297654178207250170425160099416274186129860089632422078975159330201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082P04AtanP6 : Rat := ((5214348530259758888465846086653798760255083671700780585033204735230616781595978911765967454592577650596093785746390582945041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082P04AtanH6_exact : hsum (-q11EdgeS000G017082P04AtanDown ^ 2) 6 0 = q11EdgeS000G017082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge8 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (-416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082P04AtanH5_exact : hsum (-q11EdgeS000G017082P04AtanDown ^ 2) 5 1 = q11EdgeS000G017082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge8 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (-416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-416421690342997046841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH6)) = q11EdgeS000G017082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P04AtanDown ^ 2) 5 0 q11EdgeS000G017082P04AtanH6 q11EdgeS000G017082P04AtanH5 q11EdgeS000G017082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eaa44650a24d59fd : q11EdgeS000G017082P04AtanH4 = N3.frac (13294436220547833948346367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanH4_exact : hsum (-q11EdgeS000G017082P04AtanDown ^ 2) 4 2 = q11EdgeS000G017082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge8 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (-416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P04AtanH4 = N3.frac (13294436220547833948346367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eaa44650a24d59fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-416421690342997046841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-416421690342997046841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH5) = N3.frac (-416421690342997046841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-416421690342997046841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294436220547833948346367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH5)) = N3.frac (13294436220547833948346367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294436220547833948346367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294436220547833948346367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH5)) = q11EdgeS000G017082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P04AtanDown ^ 2) 4 1 q11EdgeS000G017082P04AtanH5 q11EdgeS000G017082P04AtanH4 q11EdgeS000G017082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e4b1cee05f017d32 : q11EdgeS000G017082P04AtanH3 = N3.frac (16072212161615285004828120282677698110469175946455) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanH3_exact : hsum (-q11EdgeS000G017082P04AtanDown ^ 2) 3 3 = q11EdgeS000G017082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge8 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (-416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P04AtanH3 = N3.frac (16072212161615285004828120282677698110469175946455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e4b1cee05f017d32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P04AtanH4 = N3.frac (13294436220547833948346367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eaa44650a24d59fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-416421690342997046841 : Int) * (13294436220547833948346367 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-615121289235299344630411028773586535154575183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH4) = N3.frac (-615121289235299344630411028773586535154575183) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-615121289235299344630411028773586535154575183 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072212161615285004828120282677698110469175946455 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH4)) = N3.frac (16072212161615285004828120282677698110469175946455) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16072212161615285004828120282677698110469175946455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072212161615285004828120282677698110469175946455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH4)) = q11EdgeS000G017082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P04AtanDown ^ 2) 3 2 q11EdgeS000G017082P04AtanH4 q11EdgeS000G017082P04AtanH3 q11EdgeS000G017082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9827063071d282d6 : q11EdgeS000G017082P04AtanH2 = N3.frac (19430537128450876831545430914043061873776449318831642258092280431259604211) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanH2_exact : hsum (-q11EdgeS000G017082P04AtanDown ^ 2) 2 4 = q11EdgeS000G017082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge8 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (-416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P04AtanH2 = N3.frac (19430537128450876831545430914043061873776449318831642258092280431259604211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9827063071d282d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P04AtanH3 = N3.frac (16072212161615285004828120282677698110469175946455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e4b1cee05f017d32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-416421690342997046841 : Int) * (16072212161615285004828120282677698110469175946455 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-956116822270158774168318825808360065174709360033256249077556591842665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH3) = N3.frac (-956116822270158774168318825808360065174709360033256249077556591842665) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-956116822270158774168318825808360065174709360033256249077556591842665 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19430537128450876831545430914043061873776449318831642258092280431259604211 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH3)) = N3.frac (19430537128450876831545430914043061873776449318831642258092280431259604211) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19430537128450876831545430914043061873776449318831642258092280431259604211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19430537128450876831545430914043061873776449318831642258092280431259604211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH3)) = q11EdgeS000G017082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P04AtanDown ^ 2) 2 3 q11EdgeS000G017082P04AtanH3 q11EdgeS000G017082P04AtanH2 q11EdgeS000G017082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_695cbd8eb9fa0a33 : q11EdgeS000G017082P04AtanH1 = N3.frac (117455013084304148897528892693263282803973060389878628397153795941413692259525259267054340317969327) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanH1_exact : hsum (-q11EdgeS000G017082P04AtanDown ^ 2) 1 5 = q11EdgeS000G017082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge8 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (-416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P04AtanH1 = N3.frac (117455013084304148897528892693263282803973060389878628397153795941413692259525259267054340317969327) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_695cbd8eb9fa0a33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P04AtanH2 = N3.frac (19430537128450876831545430914043061873776449318831642258092280431259604211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9827063071d282d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-416421690342997046841 : Int) * (19430537128450876831545430914043061873776449318831642258092280431259604211 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-8091297115301878065767048687361166391896113245757983311164162936130886136656994736191487847451 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH2) = N3.frac (-8091297115301878065767048687361166391896113245757983311164162936130886136656994736191487847451) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-8091297115301878065767048687361166391896113245757983311164162936130886136656994736191487847451 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117455013084304148897528892693263282803973060389878628397153795941413692259525259267054340317969327 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH2)) = N3.frac (117455013084304148897528892693263282803973060389878628397153795941413692259525259267054340317969327) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117455013084304148897528892693263282803973060389878628397153795941413692259525259267054340317969327 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117455013084304148897528892693263282803973060389878628397153795941413692259525259267054340317969327 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH2)) = q11EdgeS000G017082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P04AtanDown ^ 2) 1 4 q11EdgeS000G017082P04AtanH2 q11EdgeS000G017082P04AtanH1 q11EdgeS000G017082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8720b6dc56eebfb9 : q11EdgeS000G017082P04AtanH0 = N3.frac (142007439689750697508148051808045501853481671775814264840703773244228125202920449219644703072341484585170795288472105387011) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanH0_exact : hsum (-q11EdgeS000G017082P04AtanDown ^ 2) 0 6 = q11EdgeS000G017082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge8 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (-416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P04AtanH0 = N3.frac (142007439689750697508148051808045501853481671775814264840703773244228125202920449219644703072341484585170795288472105387011) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8720b6dc56eebfb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P04AtanH1 = N3.frac (117455013084304148897528892693263282803973060389878628397153795941413692259525259267054340317969327) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_695cbd8eb9fa0a33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-416421690342997046841 : Int) * (117455013084304148897528892693263282803973060389878628397153795941413692259525259267054340317969327 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-16303605029274922927502652120151234652146829793028364982491365507494008005816484985791358066096143803879170029006748669 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH1) = N3.frac (-16303605029274922927502652120151234652146829793028364982491365507494008005816484985791358066096143803879170029006748669) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-16303605029274922927502652120151234652146829793028364982491365507494008005816484985791358066096143803879170029006748669 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142007439689750697508148051808045501853481671775814264840703773244228125202920449219644703072341484585170795288472105387011 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH1)) = N3.frac (142007439689750697508148051808045501853481671775814264840703773244228125202920449219644703072341484585170795288472105387011) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142007439689750697508148051808045501853481671775814264840703773244228125202920449219644703072341484585170795288472105387011 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142007439689750697508148051808045501853481671775814264840703773244228125202920449219644703072341484585170795288472105387011 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P04AtanDown ^ 2)) * q11EdgeS000G017082P04AtanH1)) = q11EdgeS000G017082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P04AtanDown ^ 2) 0 5 q11EdgeS000G017082P04AtanH1 q11EdgeS000G017082P04AtanH0 q11EdgeS000G017082P04AtanH1_exact hBridge33
theorem q11EdgeS000G017082P04AtanP0_exact : (q11EdgeS000G017082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G017082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e82d3a122d4f0fa : q11EdgeS000G017082P04AtanP1 = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanP1_exact : (q11EdgeS000G017082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G017082P04AtanP1 = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e82d3a122d4f0fa
  have hBridge2 : q11EdgeS000G017082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge10 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (416421690342997046841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P04AtanP0 * (q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (416421690342997046841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (416421690342997046841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P04AtanP0 * (q11EdgeS000G017082P04AtanDown ^ 2)) = q11EdgeS000G017082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P04AtanDown ^ 2) 0 q11EdgeS000G017082P04AtanP0 q11EdgeS000G017082P04AtanP1 q11EdgeS000G017082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c244e011a8061494 : q11EdgeS000G017082P04AtanP2 = N3.frac (173407024188118919938723736721647148079281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanP2_exact : (q11EdgeS000G017082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G017082P04AtanP2 = N3.frac (173407024188118919938723736721647148079281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c244e011a8061494
  have hBridge2 : q11EdgeS000G017082P04AtanP1 = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e82d3a122d4f0fa
  have hBridge3 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge10 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (416421690342997046841 : Int) * (416421690342997046841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (173407024188118919938723736721647148079281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P04AtanP1 * (q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (173407024188118919938723736721647148079281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173407024188118919938723736721647148079281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (173407024188118919938723736721647148079281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P04AtanP1 * (q11EdgeS000G017082P04AtanDown ^ 2)) = q11EdgeS000G017082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P04AtanDown ^ 2) 1 q11EdgeS000G017082P04AtanP1 q11EdgeS000G017082P04AtanP2 q11EdgeS000G017082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d7817e0dbde03b0b : q11EdgeS000G017082P04AtanP3 = N3.frac (72210446129765455759868680066644119360927806633313208338601321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanP3_exact : (q11EdgeS000G017082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G017082P04AtanP3 = N3.frac (72210446129765455759868680066644119360927806633313208338601321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7817e0dbde03b0b
  have hBridge2 : q11EdgeS000G017082P04AtanP2 = N3.frac (173407024188118919938723736721647148079281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c244e011a8061494
  have hBridge3 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge10 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173407024188118919938723736721647148079281 : Int) * (416421690342997046841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (72210446129765455759868680066644119360927806633313208338601321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P04AtanP2 * (q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (72210446129765455759868680066644119360927806633313208338601321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72210446129765455759868680066644119360927806633313208338601321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (72210446129765455759868680066644119360927806633313208338601321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P04AtanP2 * (q11EdgeS000G017082P04AtanDown ^ 2)) = q11EdgeS000G017082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P04AtanDown ^ 2) 2 q11EdgeS000G017082P04AtanP2 q11EdgeS000G017082P04AtanP3 q11EdgeS000G017082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f858c45f74d5a2fc : q11EdgeS000G017082P04AtanP4 = N3.frac (30069996037778860164725419125032647717666853216354846392708375358591719087461476961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanP4_exact : (q11EdgeS000G017082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G017082P04AtanP4 = N3.frac (30069996037778860164725419125032647717666853216354846392708375358591719087461476961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f858c45f74d5a2fc
  have hBridge2 : q11EdgeS000G017082P04AtanP3 = N3.frac (72210446129765455759868680066644119360927806633313208338601321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7817e0dbde03b0b
  have hBridge3 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge10 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72210446129765455759868680066644119360927806633313208338601321 : Int) * (416421690342997046841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (30069996037778860164725419125032647717666853216354846392708375358591719087461476961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P04AtanP3 * (q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (30069996037778860164725419125032647717666853216354846392708375358591719087461476961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30069996037778860164725419125032647717666853216354846392708375358591719087461476961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (30069996037778860164725419125032647717666853216354846392708375358591719087461476961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P04AtanP3 * (q11EdgeS000G017082P04AtanDown ^ 2)) = q11EdgeS000G017082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P04AtanDown ^ 2) 3 q11EdgeS000G017082P04AtanP3 q11EdgeS000G017082P04AtanP4 q11EdgeS000G017082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0695ae064880c478 : q11EdgeS000G017082P04AtanP5 = N3.frac (12521798578659096635547357523524330027297654178207250170425160099416274186129860089632422078975159330201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanP5_exact : (q11EdgeS000G017082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G017082P04AtanP5 = N3.frac (12521798578659096635547357523524330027297654178207250170425160099416274186129860089632422078975159330201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0695ae064880c478
  have hBridge2 : q11EdgeS000G017082P04AtanP4 = N3.frac (30069996037778860164725419125032647717666853216354846392708375358591719087461476961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f858c45f74d5a2fc
  have hBridge3 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge10 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30069996037778860164725419125032647717666853216354846392708375358591719087461476961 : Int) * (416421690342997046841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12521798578659096635547357523524330027297654178207250170425160099416274186129860089632422078975159330201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P04AtanP4 * (q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (12521798578659096635547357523524330027297654178207250170425160099416274186129860089632422078975159330201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12521798578659096635547357523524330027297654178207250170425160099416274186129860089632422078975159330201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12521798578659096635547357523524330027297654178207250170425160099416274186129860089632422078975159330201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P04AtanP4 * (q11EdgeS000G017082P04AtanDown ^ 2)) = q11EdgeS000G017082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P04AtanDown ^ 2) 4 q11EdgeS000G017082P04AtanP4 q11EdgeS000G017082P04AtanP5 q11EdgeS000G017082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e5e566a9517e8615 : q11EdgeS000G017082P04AtanP6 = N3.frac (5214348530259758888465846086653798760255083671700780585033204735230616781595978911765967454592577650596093785746390582945041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanP6_exact : (q11EdgeS000G017082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G017082P04AtanP6 = N3.frac (5214348530259758888465846086653798760255083671700780585033204735230616781595978911765967454592577650596093785746390582945041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e5e566a9517e8615
  have hBridge2 : q11EdgeS000G017082P04AtanP5 = N3.frac (12521798578659096635547357523524330027297654178207250170425160099416274186129860089632422078975159330201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0695ae064880c478
  have hBridge3 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20406412971 : Int) * (20406412971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (416421690342997046841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P04AtanDown ^ 2) = (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanDown) := pow_two q11EdgeS000G017082P04AtanDown
  have hBridge10 : (q11EdgeS000G017082P04AtanDown ^ 2) = N3.frac (416421690342997046841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12521798578659096635547357523524330027297654178207250170425160099416274186129860089632422078975159330201 : Int) * (416421690342997046841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5214348530259758888465846086653798760255083671700780585033204735230616781595978911765967454592577650596093785746390582945041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P04AtanP5 * (q11EdgeS000G017082P04AtanDown ^ 2)) = N3.frac (5214348530259758888465846086653798760255083671700780585033204735230616781595978911765967454592577650596093785746390582945041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5214348530259758888465846086653798760255083671700780585033204735230616781595978911765967454592577650596093785746390582945041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5214348530259758888465846086653798760255083671700780585033204735230616781595978911765967454592577650596093785746390582945041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P04AtanP5 * (q11EdgeS000G017082P04AtanDown ^ 2)) = q11EdgeS000G017082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P04AtanDown ^ 2) 5 q11EdgeS000G017082P04AtanP5 q11EdgeS000G017082P04AtanP6 q11EdgeS000G017082P04AtanP5_exact hBridge19
def q11EdgeS000G017082P04AtanSeries : QI := ⟨((45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523 : Rat) / (715 * 2 ^ 520)), ((45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G017082P04AtanShifted : QI := ⟨((45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523 : Rat) / (715 * 2 ^ 520)), ((45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G017082P04AtanPositive : QI := ⟨((72659506119410106713750876620670062585566035590937513638824597739306036325755170492155630694197699179820975173391461059280564238797347151743396543179050404531051827061531239 : Rat) / (13637542724609375 * 2 ^ 520)), ((72659506119452679693215569021399517765030531497866420804952096675164347273326476365032437121455157695126600850545384476831291363273489462395556296797446570872165414928702873 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS000G017082P04AtanValue : QI := ⟨((1706704755759 : Rat) / 1099511627776), ((1706704755761 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c5922d8d9b84b0d0 : q11EdgeS000G017082P04AtanSeries.lo = N3.frac (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1068df85e331b0f3 : q11EdgeS000G017082P04AtanSeries.hi = N3.frac (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanSeries_exact : atser q11EdgeS000G017082P04AtanRatio = q11EdgeS000G017082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082P04AtanRatio q11EdgeS000G017082P04AtanDown q11EdgeS000G017082P04AtanUp q11EdgeS000G017082P04AtanH0 q11EdgeS000G017082P04AtanP6 q11EdgeS000G017082P04AtanSeries
    q11EdgeS000G017082P04AtanDown_exact q11EdgeS000G017082P04AtanUp_exact q11EdgeS000G017082P04AtanH0_exact q11EdgeS000G017082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P04AtanDown = N3.frac (20406412971) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082P04AtanUp = N3.frac (5101603243) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G017082P04AtanH0 = N3.frac (142007439689750697508148051808045501853481671775814264840703773244228125202920449219644703072341484585170795288472105387011) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8720b6dc56eebfb9
  have hBridge7 : q11EdgeS000G017082P04AtanP6 = N3.frac (5214348530259758888465846086653798760255083671700780585033204735230616781595978911765967454592577650596093785746390582945041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e5e566a9517e8615
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (20406412971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20406412971 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (20406412971 : Int) * (142007439689750697508148051808045501853481671775814264840703773244228125202920449219644703072341484585170795288472105387011 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (2897862459263428849386569782604079731181092928436740818132166727099659565023887862036904496786872822380225871225062858141180245319681 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanH0) = N3.frac (2897862459263428849386569782604079731181092928436740818132166727099659565023887862036904496786872822380225871225062858141180245319681) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20406412971 : Int) * (5214348530259758888465846086653798760255083671700780585033204735230616781595978911765967454592577650596093785746390582945041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (106406149483207529780921983873181669007693058706885114561246557574708678968290458146503502781761830089448834111387639708241936042526811 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanP6) = N3.frac (106406149483207529780921983873181669007693058706885114561246557574708678968290458146503502781761830089448834111387639708241936042526811) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (106406149483207529780921983873181669007693058706885114561246557574708678968290458146503502781761830089448834111387639708241936042526811 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (106406149483207529780921983873181669007693058706885114561246557574708678968290458146503502781761830089448834111387639708241936042526811 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanP6) / (13 : Rat)) = N3.frac (106406149483207529780921983873181669007693058706885114561246557574708678968290458146503502781761830089448834111387639708241936042526811) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((2897862459263428849386569782604079731181092928436740818132166727099659565023887862036904496786872822380225871225062858141180245319681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (106406149483207529780921983873181669007693058706885114561246557574708678968290458146503502781761830089448834111387639708241936042526811 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanH0) - ((q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanP6) / (13 : Rat))) = N3.frac (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((2897862459263428849386569782604079731181092928436740818132166727099659565023887862036904496786872822380225871225062858141180245319681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (106406149483207529780921983873181669007693058706885114561246557574708678968290458146503502781761830089448834111387639708241936042526811 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (45542909733041573713151558072487969960166484745925009064555609160395671976587830489475306917115155055485253640950173702979111366635533947049127305083084622733 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanH0) + ((q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanP6) / (13 : Rat))) = N3.frac (45542909733041573713151558072487969960166484745925009064555609160395671976587830489475306917115155055485253640950173702979111366635533947049127305083084622733) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5101603243 : Int) * 1099511627776 - (20406412971 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082P04AtanUp - q11EdgeS000G017082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((45542909733041573713151558072487969960166484745925009064555609160395671976587830489475306917115155055485253640950173702979111366635533947049127305083084622733 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanH0) + ((q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P04AtanUp - q11EdgeS000G017082P04AtanDown)) = N3.frac (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082P04AtanSeries.lo = N3.frac (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5922d8d9b84b0d0
  have hBridge52 : q11EdgeS000G017082P04AtanSeries.hi = N3.frac (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1068df85e331b0f3
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanH0) - ((q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanP6) / (13 : Rat))) = q11EdgeS000G017082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanH0) + ((q11EdgeS000G017082P04AtanDown * q11EdgeS000G017082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P04AtanUp - q11EdgeS000G017082P04AtanDown)) = q11EdgeS000G017082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2fd9bd4d96b425ea : q11EdgeS000G017082P04AtanShifted.lo = N3.frac (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1dfaa03b4669ac64 : q11EdgeS000G017082P04AtanShifted.hi = N3.frac (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanShifted_exact : atanS q11EdgeS000G017082P04AtanReduced = q11EdgeS000G017082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082P04AtanReduced q11EdgeS000G017082P04AtanRatio q11EdgeS000G017082P04AtanIndex q11EdgeS000G017082P04AtanSeries q11EdgeS000G017082P04AtanShifted
    q11EdgeS000G017082P04AtanIndex_exact q11EdgeS000G017082P04AtanRatio_exact q11EdgeS000G017082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P04AtanSeries.lo = N3.frac (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5922d8d9b84b0d0
  have hBridge5 : q11EdgeS000G017082P04AtanSeries.hi = N3.frac (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1068df85e331b0f3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082P04AtanSeries.lo) = N3.frac (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082P04AtanSeries.hi) = N3.frac (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082P04AtanShifted.lo = N3.frac (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fd9bd4d96b425ea
  have hBridge17 : q11EdgeS000G017082P04AtanShifted.hi = N3.frac (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dfaa03b4669ac64
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082P04AtanSeries.lo) = q11EdgeS000G017082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082P04AtanSeries.hi) = q11EdgeS000G017082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f16a1eb5324af933 : q11EdgeS000G017082P04AtanPositive.lo = N3.frac (72659506119410106713750876620670062585566035590937513638824597739306036325755170492155630694197699179820975173391461059280564238797347151743396543179050404531051827061531239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56c45f62c92d4a47 : q11EdgeS000G017082P04AtanPositive.hi = N3.frac (72659506119452679693215569021399517765030531497866420804952096675164347273326476365032437121455157695126600850545384476831291363273489462395556296797446570872165414928702873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P04AtanPositive_exact : atanP q11EdgeS000G017082P04AtanMagnitude = q11EdgeS000G017082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082P04AtanMagnitude q11EdgeS000G017082P04AtanReduced q11EdgeS000G017082P04AtanShifted q11EdgeS000G017082P04AtanPositive
    q11EdgeS000G017082P04AtanReduced_exact q11EdgeS000G017082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P04AtanMagnitude = N3.frac (2070297251741853633739) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (1 : Int) * 38423732525000000000 < (2070297251741853633739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031873519216853633738 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082P04AtanShifted.lo = N3.frac (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fd9bd4d96b425ea
  have hBridge24 : q11EdgeS000G017082P04AtanShifted.hi = N3.frac (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dfaa03b4669ac64
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (45542909735273623926627492517925811979468598654535256736561063533259969202719971282731439335501173919175650400329449958730917102005779249659818429077082098573 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72659506119410106713750876620670062585566035590937513638824597739306036325755170492155630694197699179820975173391461059280564238797347151743396543179050404531051827061531239 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P04AtanShifted.hi) = N3.frac (72659506119410106713750876620670062585566035590937513638824597739306036325755170492155630694197699179820975173391461059280564238797347151743396543179050404531051827061531239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (45542909733041573713139853396044817131890583327698959080964762923937914613986093368142088962428643105089138255644179901669271994883281306681220692118406673523 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72659506119452679693215569021399517765030531497866420804952096675164347273326476365032437121455157695126600850545384476831291363273489462395556296797446570872165414928702873 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P04AtanShifted.lo) = N3.frac (72659506119452679693215569021399517765030531497866420804952096675164347273326476365032437121455157695126600850545384476831291363273489462395556296797446570872165414928702873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082P04AtanPositive.lo = N3.frac (72659506119410106713750876620670062585566035590937513638824597739306036325755170492155630694197699179820975173391461059280564238797347151743396543179050404531051827061531239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f16a1eb5324af933
  have hBridge46 : q11EdgeS000G017082P04AtanPositive.hi = N3.frac (72659506119452679693215569021399517765030531497866420804952096675164347273326476365032437121455157695126600850545384476831291363273489462395556296797446570872165414928702873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56c45f62c92d4a47
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (72659506119410106713750876620670062585566035590937513638824597739306036325755170492155630694197699179820975173391461059280564238797347151743396543179050404531051827061531239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72659506119410106713750876620670062585566035590937513638824597739306036325755170492155630694197699179820975173391461059280564238797347151743396543179050404531051827061531239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P04AtanShifted.hi) = q11EdgeS000G017082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (72659506119452679693215569021399517765030531497866420804952096675164347273326476365032437121455157695126600850545384476831291363273489462395556296797446570872165414928702873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72659506119452679693215569021399517765030531497866420804952096675164347273326476365032437121455157695126600850545384476831291363273489462395556296797446570872165414928702873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P04AtanShifted.lo) = q11EdgeS000G017082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082P04AtanValue_exact : atanI q11EdgeS000G017082P04AtanArgument = q11EdgeS000G017082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082P04AtanArgument q11EdgeS000G017082P04AtanMagnitude q11EdgeS000G017082P04AtanPositive q11EdgeS000G017082P04AtanValue
    q11EdgeS000G017082P04AtanMagnitude_exact q11EdgeS000G017082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P04AtanArgument = N3.frac (2070297251741853633739) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (0 : Int) * 38423732525000000000 ≤ (2070297251741853633739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070297251741853633739 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P04AtanPositive.lo = N3.frac (72659506119410106713750876620670062585566035590937513638824597739306036325755170492155630694197699179820975173391461059280564238797347151743396543179050404531051827061531239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f16a1eb5324af933
  have hBridge10 : q11EdgeS000G017082P04AtanPositive.hi = N3.frac (72659506119452679693215569021399517765030531497866420804952096675164347273326476365032437121455157695126600850545384476831291363273489462395556296797446570872165414928702873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56c45f62c92d4a47
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1706704755759 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (72659506119410106713750876620670062585566035590937513638824597739306036325755170492155630694197699179820975173391461059280564238797347151743396543179050404531051827061531239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22231798222467834592517585823595843877913082714456701062176256855788785471991155101364726504571140081086251957358684745744295100878256287642434645893789109843059503964094464 rfl
  have hInt13 : (72659506119410106713750876620670062585566035590937513638824597739306036325755170492155630694197699179820975173391461059280564238797347151743396543179050404531051827061531239 : Int) * 1099511627776 < ((1706704755759 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24577687470446994148671026841038823998784898543959125427434809707985927816595691033466035815689289366171427625665424269687511667727904833020163298634287690156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS000G017082P04AtanPositive.lo) = N3.frac (1706704755759) 1099511627776 := root129_rdn_cert (1706704755759 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1706704755761 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (72659506119452679693215569021399517765030531497866420804952096675164347273326476365032437121455157695126600850545384476831291363273489462395556296797446570872165414928702873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22231798480051168496509527321603278627907216793678479893844475954101586300170271716841111784791409051481164110379483415471491594454129997937711493521575378188546876477800447 rfl
  have hInt17 : (72659506119452679693215569021399517765030531497866420804952096675164347273326476365032437121455157695126600850545384476831291363273489462395556296797446570872165414928702873 : Int) * 1099511627776 ≤ (1706704755761 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24577687212863660244679085343031389248790764464737346595766590609673126988416574417989650535469020395776515472644625599960315174152031122724886451006501421811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS000G017082P04AtanPositive.hi) = N3.frac (1706704755761) 1099511627776 := root129_rup_cert (1706704755761 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082P04AtanValue.lo = N3.frac (1706704755759) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G017082P04AtanValue.hi = N3.frac (1706704755761) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706704755759 : Int) * 1099511627776 = (1706704755759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082P04AtanPositive.lo) = q11EdgeS000G017082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706704755761 : Int) * 1099511627776 = (1706704755761 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082P04AtanPositive.hi) = q11EdgeS000G017082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082P04 : EV := ⟨⟨((-106205260217 : Rat) / 137438953472), ((-849642080497 : Rat) / 1099511627776)⟩, ⟨((1109496686779 : Rat) / 2199023255552), ((1109496688275 : Rat) / 2199023255552)⟩, ⟨((1706704755759 : Rat) / 1099511627776), ((1706704755761 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G017082P04AtU_exact : edge q11EdgeS000G017082P04U q11EdgeS000G017082Y = q11EdgeS000G017082P04 := by
  refine q11Edge082_exact q11EdgeS000G017082P04U q11EdgeS000G017082Y q11EdgeS000G017082P04LogArgument q11EdgeS000G017082P04AtanArgument q11EdgeS000G017082P04LogValue q11EdgeS000G017082P04AtanValue q11EdgeS000G017082P04
    q11EdgeS000G017082P04LogArgument_exact q11EdgeS000G017082P04AtanArgument_exact q11EdgeS000G017082P04LogValue_exact q11EdgeS000G017082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P04U = N3.frac (2070297251741853633739) (1250225225792208805000) := rfl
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
  have hInt18 : (0 : Int) * 1250225225792208805000 ≤ (2070297251741853633739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070297251741853633739 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082P04LogValue.lo = N3.frac (1109496686779) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G017082P04LogValue.hi = N3.frac (1109496688275) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109496686779 : Int) * (2199023255552 : Int) = (1109496686779 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.lo) = N3.frac (1109496686779) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109496688275 : Int) * (2199023255552 : Int) = (1109496688275 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.hi) = N3.frac (1109496688275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082P04AtanValue.lo = N3.frac (1706704755759) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G017082P04AtanValue.hi = N3.frac (1706704755761) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109496686779 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089526568773 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089526568773) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2070297251741853633739 : Int) * (-1089526568773 : Int) * (2749274346194817284648059535360000 : Int) = (-2255643861030473587122434536632247 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2255643861030473587122434536632247) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (1706704755759 : Int) * (4295741165929402007262593024 : Int) = (204931146982591466754609375 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082P04AtanValue.lo) = N3.frac (204931146982591466754609375) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2255643861030473587122434536632247 : Int) * 4295741165929402007262593024 + (204931146982591466754609375 : Int) * 2749274346194817284648059535360000) * (2749274346194817284648059535360000 : Int) = (-2124487926961615048399484536632247 : Int) * 2749274346194817284648059535360000 * 4295741165929402007262593024 := rfl
  have hBridge57 : ((q11EdgeS000G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P04AtanValue.lo)) = N3.frac (-2124487926961615048399484536632247) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109496688275 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089526567277 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089526567277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (24329861470750595439363358720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2070297251741853633739 : Int) * (-1089526567277 : Int) * (24329861470750595439363358720000 : Int) = (-19961450070206273438200190270431 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.hi) - (1 : Rat))) = N3.frac (-19961450070206273438200190270431) (24329861470750595439363358720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (1706704755761 : Int) * (4295741165929402007262593024 : Int) = (204931146982831615082890625 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082P04AtanValue.hi) = N3.frac (204931146982831615082890625) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (24329861470750595439363358720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-19961450070206273438200190270431 : Int) * 4295741165929402007262593024 + (204931146982831615082890625 : Int) * 24329861470750595439363358720000) * (2749274346194817284648059535360000 : Int) = (-2124487923864296664863571500558703 : Int) * 24329861470750595439363358720000 * 4295741165929402007262593024 := rfl
  have hBridge77 : ((q11EdgeS000G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P04AtanValue.hi)) = N3.frac (-2124487923864296664863571500558703) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749274346194817284648059535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-849642081736 : Int) * 2749274346194817284648059535360000 ≤ (-2124487926961615048399484536632247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 319748206917911344272302122467328 rfl
  have hInt80 : (-2124487926961615048399484536632247 : Int) * 1099511627776 < ((-849642081736 : Int)+1) * 2749274346194817284648059535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2429526139276905940375757412892671 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P04AtanValue.lo))) = N3.frac (-849642081736) 1099511627776 := root129_rdn_cert (-849642081736 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749274346194817284648059535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-849642080497 : Int)-1) * 2749274346194817284648059535360000 < (-2124487923864296664863571500558703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255685239834933797575168435945471 rfl
  have hInt84 : (-2124487923864296664863571500558703 : Int) * 1099511627776 ≤ (-849642080497 : Int) * 2749274346194817284648059535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 493589106359883487072891099414528 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P04AtanValue.hi))) = N3.frac (-849642080497) 1099511627776 := root129_rup_cert (-849642080497 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082P04.g.lo = N3.frac (-106205260217) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-849642081736 : Int) * 137438953472 = (-106205260217 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P04AtanValue.lo))) = q11EdgeS000G017082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082P04.g.hi = N3.frac (-849642080497) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-849642080497 : Int) * 1099511627776 = (-849642080497 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P04AtanValue.hi))) = q11EdgeS000G017082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082P04.l.lo = N3.frac (1109496686779) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109496686779 : Int) * 2199023255552 = (1109496686779 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.lo) = q11EdgeS000G017082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082P04.l.hi = N3.frac (1109496688275) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109496688275 : Int) * 2199023255552 = (1109496688275 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P04LogValue.hi) = q11EdgeS000G017082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082P04.a.lo = N3.frac (1706704755759) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1706704755759 : Int) * 1099511627776 = (1706704755759 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G017082P04AtanValue.lo = q11EdgeS000G017082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082P04.a.hi = N3.frac (1706704755761) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1706704755761 : Int) * 1099511627776 = (1706704755761 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G017082P04AtanValue.hi = q11EdgeS000G017082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082P04_exact : edge (q11EdgeS000G017082X - pinnedEdge 4) q11EdgeS000G017082Y = q11EdgeS000G017082P04 := by
  rw [q11EdgeS000G017082P04U_exact]
  exact q11EdgeS000G017082P04AtU_exact

end Li2Lean.P0.Q11Data
end
