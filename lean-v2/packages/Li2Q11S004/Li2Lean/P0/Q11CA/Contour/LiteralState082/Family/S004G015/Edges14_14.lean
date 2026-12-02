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
def q11EdgeS004G015082E0U : Rat := ((11657912255774686049 : Rat) / 5495913327066005000)
def q11EdgeS004G015082E0LogArgument : Rat := ((151605951597017590032027055714515230401 : Rat) / 30205063298621724447301626660025000000)
def q11EdgeS004G015082E0AtanArgument : Rat := ((11657912255774686049 : Rat) / 3962200579687500000)
theorem q11EdgeS004G015082E0U_exact : q11EdgeS004G015082X = q11EdgeS004G015082E0U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082E0U = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11657912255774686049 : Int) * 5495913327066005000 = (11657912255774686049 : Int) * 5495913327066005000 := rfl
  have hBridge6 : q11EdgeS004G015082X = q11EdgeS004G015082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G015082E0LogArgument_exact : q11EdgeS004G015082E0U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082E0LogArgument := by
  have hBridge1 : q11EdgeS004G015082E0U = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hInt2 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11657912255774686049 : Int) * (11657912255774686049 : Int) * (30205063298621724447301626660025000000 : Int) = (135906918163341628994429399464515230401 : Int) * 5495913327066005000 * 5495913327066005000 := rfl
  have hBridge6 : (q11EdgeS004G015082E0U * q11EdgeS004G015082E0U) = N3.frac (135906918163341628994429399464515230401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0U ^ 2) = (q11EdgeS004G015082E0U * q11EdgeS004G015082E0U) := pow_two q11EdgeS004G015082E0U
  have hBridge8 : (q11EdgeS004G015082E0U ^ 2) = N3.frac (135906918163341628994429399464515230401) (30205063298621724447301626660025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((135906918163341628994429399464515230401 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 30205063298621724447301626660025000000) * (30205063298621724447301626660025000000 : Int) = (151605951597017590032027055714515230401 : Int) * 30205063298621724447301626660025000000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082E0U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (151605951597017590032027055714515230401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082E0LogArgument = N3.frac (151605951597017590032027055714515230401) (30205063298621724447301626660025000000) := rfl
  have hInt23 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151605951597017590032027055714515230401 : Int) * 30205063298621724447301626660025000000 = (151605951597017590032027055714515230401 : Int) * 30205063298621724447301626660025000000 := rfl
  have hBridge26 : ((q11EdgeS004G015082E0U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082E0AtanArgument_exact : q11EdgeS004G015082E0U / q11EdgeS004G015082Y = q11EdgeS004G015082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G015082E0U = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11657912255774686049 : Int) * 1099182665413201 * (3962200579687500000 : Int) = (11657912255774686049 : Int) * 5495913327066005000 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082E0U / q11EdgeS004G015082Y) = N3.frac (11657912255774686049) (3962200579687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082E0AtanArgument = N3.frac (11657912255774686049) (3962200579687500000) := rfl
  have hInt10 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11657912255774686049 : Int) * 3962200579687500000 = (11657912255774686049 : Int) * 3962200579687500000 := rfl
  have hBridge13 : (q11EdgeS004G015082E0U / q11EdgeS004G015082Y) = q11EdgeS004G015082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082E0LogK : Int := 2
def q11EdgeS004G015082E0LogDown : Rat := ((172459192699 : Rat) / 137438953472)
def q11EdgeS004G015082E0LogUp : Rat := ((1379673541593 : Rat) / 1099511627776)
def q11EdgeS004G015082E0LogY : Rat := ((35020239227 : Rat) / 309898146171)
theorem q11EdgeS004G015082E0LogK_exact : logRed q11EdgeS004G015082E0LogArgument = q11EdgeS004G015082E0LogK := by
  have hBridge1 : q11EdgeS004G015082E0LogArgument = N3.frac (151605951597017590032027055714515230401) (30205063298621724447301626660025000000) := rfl
  have hInt2 : (30205063298621724447301626660025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5035065981463221084962396032870070399 : Int) * 151605951597017590032027055714515230401 + (25272119509457704281624474377360042343 : Int) * 30205063298621724447301626660025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082E0LogArgument.num = (151605951597017590032027055714515230401 : Int) ∧ q11EdgeS004G015082E0LogArgument.den = (30205063298621724447301626660025000000 : Nat) := N3.canonical hInt2 (-5035065981463221084962396032870070399) (25272119509457704281624474377360042343) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 151605951597017590032027055714515230401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (151605951597017590032027055714515230401 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 151605951597017590032027055714515230401 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 30205063298621724447301626660025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30205063298621724447301626660025000000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30205063298621724447301626660025000000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (120820253194486897789206506640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151605951597017590032027055714515230401 : Int) * 1 * (120820253194486897789206506640100000000 : Int) = (151605951597017590032027055714515230401 : Int) * 30205063298621724447301626660025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082E0LogArgument / pow2z (2 : Int)) = N3.frac (151605951597017590032027055714515230401) (120820253194486897789206506640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (120820253194486897789206506640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120820253194486897789206506640099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (151605951597017590032027055714515230401 : Int) * 3 ≤ (4 : Int) * 120820253194486897789206506640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28463157986894821060744859416854308797 rfl
  have hBridge42 : (q11EdgeS004G015082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (120820253194486897789206506640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120820253194486897789206506640099999999 rfl
  have hInt45 : (2 : Int) * 120820253194486897789206506640100000000 ≤ (151605951597017590032027055714515230401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213177348402078974517668153863345691203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 124 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G015082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 151605951597017590032027055714515230401 : Int) - (Nat.log2 30205063298621724447301626660025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G015082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G015082E0LogDown_exact : rdn (q11EdgeS004G015082E0LogArgument / pow2z q11EdgeS004G015082E0LogK) = q11EdgeS004G015082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G015082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G015082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E0LogArgument = N3.frac (151605951597017590032027055714515230401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (120820253194486897789206506640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151605951597017590032027055714515230401 : Int) * 1 * (120820253194486897789206506640100000000 : Int) = (151605951597017590032027055714515230401 : Int) * 30205063298621724447301626660025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E0LogArgument / pow2z q11EdgeS004G015082E0LogK) = N3.frac (151605951597017590032027055714515230401) (120820253194486897789206506640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (120820253194486897789206506640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1379673541592 : Int) * 120820253194486897789206506640100000000 ≤ (151605951597017590032027055714515230401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86387360942843913942252203907991218176 rfl
  have hInt18 : (151605951597017590032027055714515230401 : Int) * 1099511627776 < ((1379673541592 : Int)+1) * 120820253194486897789206506640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34432892251642983846954302732108781823 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082E0LogArgument / pow2z q11EdgeS004G015082E0LogK)) = N3.frac (1379673541592) 1099511627776 := root129_rdn_cert (1379673541592 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082E0LogDown = N3.frac (172459192699) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1379673541592 : Int) * 137438953472 = (172459192699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082E0LogArgument / pow2z q11EdgeS004G015082E0LogK)) = q11EdgeS004G015082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082E0LogUp_exact : rup (q11EdgeS004G015082E0LogArgument / pow2z q11EdgeS004G015082E0LogK) = q11EdgeS004G015082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G015082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G015082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E0LogArgument = N3.frac (151605951597017590032027055714515230401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (120820253194486897789206506640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151605951597017590032027055714515230401 : Int) * 1 * (120820253194486897789206506640100000000 : Int) = (151605951597017590032027055714515230401 : Int) * 30205063298621724447301626660025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E0LogArgument / pow2z q11EdgeS004G015082E0LogK) = N3.frac (151605951597017590032027055714515230401) (120820253194486897789206506640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (120820253194486897789206506640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1379673541593 : Int)-1) * 120820253194486897789206506640100000000 < (151605951597017590032027055714515230401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86387360942843913942252203907991218175 rfl
  have hInt18 : (151605951597017590032027055714515230401 : Int) * 1099511627776 ≤ (1379673541593 : Int) * 120820253194486897789206506640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34432892251642983846954302732108781824 rfl
  have hBridge19 : (rup (q11EdgeS004G015082E0LogArgument / pow2z q11EdgeS004G015082E0LogK)) = N3.frac (1379673541593) 1099511627776 := root129_rup_cert (1379673541593 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082E0LogUp = N3.frac (1379673541593) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1379673541593 : Int) * 1099511627776 = (1379673541593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082E0LogArgument / pow2z q11EdgeS004G015082E0LogK)) = q11EdgeS004G015082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082E0LogY_exact : logCoordinate q11EdgeS004G015082E0LogDown = q11EdgeS004G015082E0LogY := by
  have hBridge1 : q11EdgeS004G015082E0LogDown = N3.frac (172459192699) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((172459192699 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (35020239227 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082E0LogDown - (1 : Rat)) = N3.frac (35020239227) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((172459192699 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (309898146171 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082E0LogDown + (1 : Rat)) = N3.frac (309898146171) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35020239227 : Int) * 137438953472 * (309898146171 : Int) = (35020239227 : Int) * 137438953472 * (309898146171 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082E0LogDown - (1 : Rat)) / (q11EdgeS004G015082E0LogDown + (1 : Rat))) = N3.frac (35020239227) (309898146171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082E0LogDown = ((q11EdgeS004G015082E0LogDown - (1 : Rat)) / (q11EdgeS004G015082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082E0LogDown = N3.frac (35020239227) (309898146171) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt23 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35020239227 : Int) * 309898146171 = (35020239227 : Int) * 309898146171 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082E0LogDown = q11EdgeS004G015082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082E0LogH0 : Rat := ((1052902738511780361094323364471148028107497354704546429716884414414511911775852115504025206647968002186420736542040804 : Rat) / 1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795)
def q11EdgeS004G015082E0LogH1 : Rat := ((3667038102193472668122175487896456874537692241051712080283291029872917830983567986431533416121 : Rat) / 10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995)
def q11EdgeS004G015082E0LogH2 : Rat := ((22943847647991519843142522737856346959437099350621179638575386837298464 : Rat) / 113671958951761033264393467198429387762157309696118277490060618531800195)
def q11EdgeS004G015082E0LogH3 : Rat := ((34157359377631069541050347831404190697563782765 : Rat) / 236725685883252051084919014752110326140207342079)
def q11EdgeS004G015082E0LogH4 : Rat := ((39534934274151632873756 : Rat) / 352135157000815767191217)
def q11EdgeS004G015082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082E0LogP1 : Rat := ((1226417155516309557529 : Rat) / 96036861000222481961241)
def q11EdgeS004G015082E0LogP2 : Rat := ((1504099039344715822554625579185791760585841 : Rat) / 9223078670776053938373468107225077641826260081)
def q11EdgeS004G015082E0LogP3 : Rat := ((1844652865447960152864792923362689958661809748493964468532346889 : Rat) / 885755524299436622839429614533216008536290724904817746675797027520521)
def q11EdgeS004G015082E0LogP4 : Rat := ((2262313920157696995983842715635847688272685178243123730363825465955464461283529677281 : Rat) / 85065180167324181952165916102610743609641692337591471926036912651531543555450603563454126561)
def q11EdgeS004G015082E0LogP5 : Rat := ((2774540602844754200274868779177660660407787710334507310381213653684596709826202224394015714647293273798649 : Rat) / 8169392883688194672195812034227853530208139768068707755574758933728616969569528750202141296931459478469625910622201)
def q11EdgeS004G015082E0LogP6 : Rat := ((3402744194005370183976424745980071576248494527608865355353003504602158654035319044269156028750375069087791863916073314227978321 : Rat) / 784562848826969861625520983261456343162320022649057117546297271795304139247561791066903068407623408431859066740345182336903817853076111441)
theorem q11EdgeS004G015082E0LogH6_exact : hsum (q11EdgeS004G015082E0LogY ^ 2) 6 0 = q11EdgeS004G015082E0LogH6 := by
  have hBridge1 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt2 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge6 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge8 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082E0LogH5_exact : hsum (q11EdgeS004G015082E0LogY ^ 2) 5 1 = q11EdgeS004G015082E0LogH5 := by
  have hBridge1 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt2 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge6 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge8 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1226417155516309557529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 96036861000222481961241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH6)) = q11EdgeS004G015082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082E0LogY ^ 2) 5 0 q11EdgeS004G015082E0LogH6 q11EdgeS004G015082E0LogH5 q11EdgeS004G015082E0LogH6_exact hBridge32
theorem q11EdgeS004G015082E0LogH4_exact : hsum (q11EdgeS004G015082E0LogY ^ 2) 4 2 = q11EdgeS004G015082E0LogH4 := by
  have hBridge1 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt2 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge6 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge8 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E0LogH4 = N3.frac (39534934274151632873756) (352135157000815767191217) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1056405471002447301573651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1226417155516309557529 : Int) * (1 : Int) * (1056405471002447301573651 : Int) = (1226417155516309557529 : Int) * 96036861000222481961241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH5) = N3.frac (1226417155516309557529) (1056405471002447301573651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1056405471002447301573651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352135157000815767191217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1056405471002447301573651 + (1226417155516309557529 : Int) * 9) * (352135157000815767191217 : Int) = (39534934274151632873756 : Int) * 9 * 1056405471002447301573651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH5)) = N3.frac (39534934274151632873756) (352135157000815767191217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352135157000815767191217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352135157000815767191217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39534934274151632873756 : Int) * 352135157000815767191217 = (39534934274151632873756 : Int) * 352135157000815767191217 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH5)) = q11EdgeS004G015082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082E0LogY ^ 2) 4 1 q11EdgeS004G015082E0LogH5 q11EdgeS004G015082E0LogH4 q11EdgeS004G015082E0LogH5_exact hBridge32
theorem q11EdgeS004G015082E0LogH3_exact : hsum (q11EdgeS004G015082E0LogY ^ 2) 3 3 = q11EdgeS004G015082E0LogH3 := by
  have hBridge1 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt2 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge6 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge8 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E0LogH3 = N3.frac (34157359377631069541050347831404190697563782765) (236725685883252051084919014752110326140207342079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082E0LogH4 = N3.frac (39534934274151632873756) (352135157000815767191217) := rfl
  have hInt19 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352135157000815767191217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33817955126178864440702716393158618020029620297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1226417155516309557529 : Int) * (39534934274151632873756 : Int) * (33817955126178864440702716393158618020029620297 : Int) = (48486321636029300049661634035081811076308924 : Int) * 96036861000222481961241 * 352135157000815767191217 := rfl
  have hBridge23 : ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH4) = N3.frac (48486321636029300049661634035081811076308924) (33817955126178864440702716393158618020029620297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33817955126178864440702716393158618020029620297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (236725685883252051084919014752110326140207342079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33817955126178864440702716393158618020029620297 + (48486321636029300049661634035081811076308924 : Int) * 7) * (236725685883252051084919014752110326140207342079 : Int) = (34157359377631069541050347831404190697563782765 : Int) * 7 * 33817955126178864440702716393158618020029620297 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH4)) = N3.frac (34157359377631069541050347831404190697563782765) (236725685883252051084919014752110326140207342079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (236725685883252051084919014752110326140207342079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (236725685883252051084919014752110326140207342079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34157359377631069541050347831404190697563782765 : Int) * 236725685883252051084919014752110326140207342079 = (34157359377631069541050347831404190697563782765 : Int) * 236725685883252051084919014752110326140207342079 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH4)) = q11EdgeS004G015082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082E0LogY ^ 2) 3 2 q11EdgeS004G015082E0LogH4 q11EdgeS004G015082E0LogH3 q11EdgeS004G015082E0LogH4_exact hBridge32
theorem q11EdgeS004G015082E0LogH2_exact : hsum (q11EdgeS004G015082E0LogY ^ 2) 2 4 = q11EdgeS004G015082E0LogH2 := by
  have hBridge1 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt2 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge6 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge8 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E0LogH2 = N3.frac (22943847647991519843142522737856346959437099350621179638575386837298464) (113671958951761033264393467198429387762157309696118277490060618531800195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082E0LogH3 = N3.frac (34157359377631069541050347831404190697563782765) (236725685883252051084919014752110326140207342079) := rfl
  have hInt19 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (236725685883252051084919014752110326140207342079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22734391790352206652878693439685877552431461939223655498012123706360039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1226417155516309557529 : Int) * (34157359377631069541050347831404190697563782765 : Int) * (22734391790352206652878693439685877552431461939223655498012123706360039 : Int) = (41891171527862638052765859634093881401127482279504828112652626187685 : Int) * 96036861000222481961241 * 236725685883252051084919014752110326140207342079 := rfl
  have hBridge23 : ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH3) = N3.frac (41891171527862638052765859634093881401127482279504828112652626187685) (22734391790352206652878693439685877552431461939223655498012123706360039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22734391790352206652878693439685877552431461939223655498012123706360039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113671958951761033264393467198429387762157309696118277490060618531800195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22734391790352206652878693439685877552431461939223655498012123706360039 + (41891171527862638052765859634093881401127482279504828112652626187685 : Int) * 5) * (113671958951761033264393467198429387762157309696118277490060618531800195 : Int) = (22943847647991519843142522737856346959437099350621179638575386837298464 : Int) * 5 * 22734391790352206652878693439685877552431461939223655498012123706360039 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH3)) = N3.frac (22943847647991519843142522737856346959437099350621179638575386837298464) (113671958951761033264393467198429387762157309696118277490060618531800195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113671958951761033264393467198429387762157309696118277490060618531800195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113671958951761033264393467198429387762157309696118277490060618531800195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22943847647991519843142522737856346959437099350621179638575386837298464 : Int) * 113671958951761033264393467198429387762157309696118277490060618531800195 = (22943847647991519843142522737856346959437099350621179638575386837298464 : Int) * 113671958951761033264393467198429387762157309696118277490060618531800195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH3)) = q11EdgeS004G015082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082E0LogY ^ 2) 2 3 q11EdgeS004G015082E0LogH3 q11EdgeS004G015082E0LogH2 q11EdgeS004G015082E0LogH3_exact hBridge32
theorem q11EdgeS004G015082E0LogH1_exact : hsum (q11EdgeS004G015082E0LogY ^ 2) 1 5 = q11EdgeS004G015082E0LogH1 := by
  have hBridge1 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt2 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge6 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge8 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E0LogH1 = N3.frac (3667038102193472668122175487896456874537692241051712080283291029872917830983567986431533416121) (10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082E0LogH2 = N3.frac (22943847647991519843142522737856346959437099350621179638575386837298464) (113671958951761033264393467198429387762157309696118277490060618531800195) := rfl
  have hInt19 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113671958951761033264393467198429387762157309696118277490060618531800195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1226417155516309557529 : Int) * (22943847647991519843142522737856346959437099350621179638575386837298464 : Int) * (10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 : Int) = (28138728369049329057300187951441731236353179943632447891711988668512912222625500661551335456 : Int) * 96036861000222481961241 * 113671958951761033264393467198429387762157309696118277490060618531800195 := rfl
  have hBridge23 : ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH2) = N3.frac (28138728369049329057300187951441731236353179943632447891711988668512912222625500661551335456) (10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 + (28138728369049329057300187951441731236353179943632447891711988668512912222625500661551335456 : Int) * 3) * (10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 : Int) = (3667038102193472668122175487896456874537692241051712080283291029872917830983567986431533416121 : Int) * 3 * 10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH2)) = N3.frac (3667038102193472668122175487896456874537692241051712080283291029872917830983567986431533416121) (10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3667038102193472668122175487896456874537692241051712080283291029872917830983567986431533416121 : Int) * 10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 = (3667038102193472668122175487896456874537692241051712080283291029872917830983567986431533416121 : Int) * 10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH2)) = q11EdgeS004G015082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082E0LogY ^ 2) 1 4 q11EdgeS004G015082E0LogH2 q11EdgeS004G015082E0LogH1 q11EdgeS004G015082E0LogH2_exact hBridge32
theorem q11EdgeS004G015082E0LogH0_exact : hsum (q11EdgeS004G015082E0LogY ^ 2) 0 6 = q11EdgeS004G015082E0LogH0 := by
  have hBridge1 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt2 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge6 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge8 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E0LogH0 = N3.frac (1052902738511780361094323364471148028107497354704546429716884414414511911775852115504025206647968002186420736542040804) (1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082E0LogH1 = N3.frac (3667038102193472668122175487896456874537692241051712080283291029872917830983567986431533416121) (10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995) := rfl
  have hInt19 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1226417155516309557529 : Int) * (3667038102193472668122175487896456874537692241051712080283291029872917830983567986431533416121 : Int) * (1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 : Int) = (4497318438462044829194153411906825064119417802395601084790351252672734014429259228083740208430702449485411345525009 : Int) * 96036861000222481961241 * 10916698121473270017194625899835045429904017183324238897174737123613214756282827457309946241995 := rfl
  have hBridge23 : ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH1) = N3.frac (4497318438462044829194153411906825064119417802395601084790351252672734014429259228083740208430702449485411345525009) (1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 + (4497318438462044829194153411906825064119417802395601084790351252672734014429259228083740208430702449485411345525009 : Int) * 1) * (1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 : Int) = (1052902738511780361094323364471148028107497354704546429716884414414511911775852115504025206647968002186420736542040804 : Int) * 1 * 1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH1)) = N3.frac (1052902738511780361094323364471148028107497354704546429716884414414511911775852115504025206647968002186420736542040804) (1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1052902738511780361094323364471148028107497354704546429716884414414511911775852115504025206647968002186420736542040804 : Int) * 1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 = (1052902738511780361094323364471148028107497354704546429716884414414511911775852115504025206647968002186420736542040804 : Int) * 1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082E0LogY ^ 2) * q11EdgeS004G015082E0LogH1)) = q11EdgeS004G015082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082E0LogY ^ 2) 0 5 q11EdgeS004G015082E0LogH1 q11EdgeS004G015082E0LogH0 q11EdgeS004G015082E0LogH1_exact hBridge32
theorem q11EdgeS004G015082E0LogP0_exact : (q11EdgeS004G015082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082E0LogP0 := by
  have hBridge1 : q11EdgeS004G015082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082E0LogP1_exact : (q11EdgeS004G015082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082E0LogP1 := by
  have hBridge1 : q11EdgeS004G015082E0LogP1 = N3.frac (1226417155516309557529) (96036861000222481961241) := rfl
  have hBridge2 : q11EdgeS004G015082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt4 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge8 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge10 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1226417155516309557529 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 1 * 96036861000222481961241 := rfl
  have hBridge15 : (q11EdgeS004G015082E0LogP0 * (q11EdgeS004G015082E0LogY ^ 2)) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1226417155516309557529 : Int) * 96036861000222481961241 = (1226417155516309557529 : Int) * 96036861000222481961241 := rfl
  have hBridge19 : (q11EdgeS004G015082E0LogP0 * (q11EdgeS004G015082E0LogY ^ 2)) = q11EdgeS004G015082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E0LogY ^ 2) 0 q11EdgeS004G015082E0LogP0 q11EdgeS004G015082E0LogP1 q11EdgeS004G015082E0LogP0_exact hBridge19
theorem q11EdgeS004G015082E0LogP2_exact : (q11EdgeS004G015082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082E0LogP2 := by
  have hBridge1 : q11EdgeS004G015082E0LogP2 = N3.frac (1504099039344715822554625579185791760585841) (9223078670776053938373468107225077641826260081) := rfl
  have hBridge2 : q11EdgeS004G015082E0LogP1 = N3.frac (1226417155516309557529) (96036861000222481961241) := rfl
  have hBridge3 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt4 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge8 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge10 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge9.trans hBridge8
  have hInt11 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9223078670776053938373468107225077641826260081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1226417155516309557529 : Int) * (1226417155516309557529 : Int) * (9223078670776053938373468107225077641826260081 : Int) = (1504099039344715822554625579185791760585841 : Int) * 96036861000222481961241 * 96036861000222481961241 := rfl
  have hBridge15 : (q11EdgeS004G015082E0LogP1 * (q11EdgeS004G015082E0LogY ^ 2)) = N3.frac (1504099039344715822554625579185791760585841) (9223078670776053938373468107225077641826260081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9223078670776053938373468107225077641826260081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9223078670776053938373468107225077641826260081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1504099039344715822554625579185791760585841 : Int) * 9223078670776053938373468107225077641826260081 = (1504099039344715822554625579185791760585841 : Int) * 9223078670776053938373468107225077641826260081 := rfl
  have hBridge19 : (q11EdgeS004G015082E0LogP1 * (q11EdgeS004G015082E0LogY ^ 2)) = q11EdgeS004G015082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E0LogY ^ 2) 1 q11EdgeS004G015082E0LogP1 q11EdgeS004G015082E0LogP2 q11EdgeS004G015082E0LogP1_exact hBridge19
theorem q11EdgeS004G015082E0LogP3_exact : (q11EdgeS004G015082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082E0LogP3 := by
  have hBridge1 : q11EdgeS004G015082E0LogP3 = N3.frac (1844652865447960152864792923362689958661809748493964468532346889) (885755524299436622839429614533216008536290724904817746675797027520521) := rfl
  have hBridge2 : q11EdgeS004G015082E0LogP2 = N3.frac (1504099039344715822554625579185791760585841) (9223078670776053938373468107225077641826260081) := rfl
  have hBridge3 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt4 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge8 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge10 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge9.trans hBridge8
  have hInt11 : (9223078670776053938373468107225077641826260081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (885755524299436622839429614533216008536290724904817746675797027520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1504099039344715822554625579185791760585841 : Int) * (1226417155516309557529 : Int) * (885755524299436622839429614533216008536290724904817746675797027520521 : Int) = (1844652865447960152864792923362689958661809748493964468532346889 : Int) * 9223078670776053938373468107225077641826260081 * 96036861000222481961241 := rfl
  have hBridge15 : (q11EdgeS004G015082E0LogP2 * (q11EdgeS004G015082E0LogY ^ 2)) = N3.frac (1844652865447960152864792923362689958661809748493964468532346889) (885755524299436622839429614533216008536290724904817746675797027520521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (885755524299436622839429614533216008536290724904817746675797027520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (885755524299436622839429614533216008536290724904817746675797027520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1844652865447960152864792923362689958661809748493964468532346889 : Int) * 885755524299436622839429614533216008536290724904817746675797027520521 = (1844652865447960152864792923362689958661809748493964468532346889 : Int) * 885755524299436622839429614533216008536290724904817746675797027520521 := rfl
  have hBridge19 : (q11EdgeS004G015082E0LogP2 * (q11EdgeS004G015082E0LogY ^ 2)) = q11EdgeS004G015082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E0LogY ^ 2) 2 q11EdgeS004G015082E0LogP2 q11EdgeS004G015082E0LogP3 q11EdgeS004G015082E0LogP2_exact hBridge19
theorem q11EdgeS004G015082E0LogP4_exact : (q11EdgeS004G015082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082E0LogP4 := by
  have hBridge1 : q11EdgeS004G015082E0LogP4 = N3.frac (2262313920157696995983842715635847688272685178243123730363825465955464461283529677281) (85065180167324181952165916102610743609641692337591471926036912651531543555450603563454126561) := rfl
  have hBridge2 : q11EdgeS004G015082E0LogP3 = N3.frac (1844652865447960152864792923362689958661809748493964468532346889) (885755524299436622839429614533216008536290724904817746675797027520521) := rfl
  have hBridge3 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt4 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge8 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge10 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge9.trans hBridge8
  have hInt11 : (885755524299436622839429614533216008536290724904817746675797027520521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85065180167324181952165916102610743609641692337591471926036912651531543555450603563454126561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1844652865447960152864792923362689958661809748493964468532346889 : Int) * (1226417155516309557529 : Int) * (85065180167324181952165916102610743609641692337591471926036912651531543555450603563454126561 : Int) = (2262313920157696995983842715635847688272685178243123730363825465955464461283529677281 : Int) * 885755524299436622839429614533216008536290724904817746675797027520521 * 96036861000222481961241 := rfl
  have hBridge15 : (q11EdgeS004G015082E0LogP3 * (q11EdgeS004G015082E0LogY ^ 2)) = N3.frac (2262313920157696995983842715635847688272685178243123730363825465955464461283529677281) (85065180167324181952165916102610743609641692337591471926036912651531543555450603563454126561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85065180167324181952165916102610743609641692337591471926036912651531543555450603563454126561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85065180167324181952165916102610743609641692337591471926036912651531543555450603563454126561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2262313920157696995983842715635847688272685178243123730363825465955464461283529677281 : Int) * 85065180167324181952165916102610743609641692337591471926036912651531543555450603563454126561 = (2262313920157696995983842715635847688272685178243123730363825465955464461283529677281 : Int) * 85065180167324181952165916102610743609641692337591471926036912651531543555450603563454126561 := rfl
  have hBridge19 : (q11EdgeS004G015082E0LogP3 * (q11EdgeS004G015082E0LogY ^ 2)) = q11EdgeS004G015082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E0LogY ^ 2) 3 q11EdgeS004G015082E0LogP3 q11EdgeS004G015082E0LogP4 q11EdgeS004G015082E0LogP3_exact hBridge19
theorem q11EdgeS004G015082E0LogP5_exact : (q11EdgeS004G015082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082E0LogP5 := by
  have hBridge1 : q11EdgeS004G015082E0LogP5 = N3.frac (2774540602844754200274868779177660660407787710334507310381213653684596709826202224394015714647293273798649) (8169392883688194672195812034227853530208139768068707755574758933728616969569528750202141296931459478469625910622201) := rfl
  have hBridge2 : q11EdgeS004G015082E0LogP4 = N3.frac (2262313920157696995983842715635847688272685178243123730363825465955464461283529677281) (85065180167324181952165916102610743609641692337591471926036912651531543555450603563454126561) := rfl
  have hBridge3 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt4 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge8 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge10 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge9.trans hBridge8
  have hInt11 : (85065180167324181952165916102610743609641692337591471926036912651531543555450603563454126561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8169392883688194672195812034227853530208139768068707755574758933728616969569528750202141296931459478469625910622201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2262313920157696995983842715635847688272685178243123730363825465955464461283529677281 : Int) * (1226417155516309557529 : Int) * (8169392883688194672195812034227853530208139768068707755574758933728616969569528750202141296931459478469625910622201 : Int) = (2774540602844754200274868779177660660407787710334507310381213653684596709826202224394015714647293273798649 : Int) * 85065180167324181952165916102610743609641692337591471926036912651531543555450603563454126561 * 96036861000222481961241 := rfl
  have hBridge15 : (q11EdgeS004G015082E0LogP4 * (q11EdgeS004G015082E0LogY ^ 2)) = N3.frac (2774540602844754200274868779177660660407787710334507310381213653684596709826202224394015714647293273798649) (8169392883688194672195812034227853530208139768068707755574758933728616969569528750202141296931459478469625910622201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8169392883688194672195812034227853530208139768068707755574758933728616969569528750202141296931459478469625910622201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8169392883688194672195812034227853530208139768068707755574758933728616969569528750202141296931459478469625910622201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2774540602844754200274868779177660660407787710334507310381213653684596709826202224394015714647293273798649 : Int) * 8169392883688194672195812034227853530208139768068707755574758933728616969569528750202141296931459478469625910622201 = (2774540602844754200274868779177660660407787710334507310381213653684596709826202224394015714647293273798649 : Int) * 8169392883688194672195812034227853530208139768068707755574758933728616969569528750202141296931459478469625910622201 := rfl
  have hBridge19 : (q11EdgeS004G015082E0LogP4 * (q11EdgeS004G015082E0LogY ^ 2)) = q11EdgeS004G015082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E0LogY ^ 2) 4 q11EdgeS004G015082E0LogP4 q11EdgeS004G015082E0LogP5 q11EdgeS004G015082E0LogP4_exact hBridge19
theorem q11EdgeS004G015082E0LogP6_exact : (q11EdgeS004G015082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082E0LogP6 := by
  have hBridge1 : q11EdgeS004G015082E0LogP6 = N3.frac (3402744194005370183976424745980071576248494527608865355353003504602158654035319044269156028750375069087791863916073314227978321) (784562848826969861625520983261456343162320022649057117546297271795304139247561791066903068407623408431859066740345182336903817853076111441) := rfl
  have hBridge2 : q11EdgeS004G015082E0LogP5 = N3.frac (2774540602844754200274868779177660660407787710334507310381213653684596709826202224394015714647293273798649) (8169392883688194672195812034227853530208139768068707755574758933728616969569528750202141296931459478469625910622201) := rfl
  have hBridge3 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hInt4 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge8 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge10 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge9.trans hBridge8
  have hInt11 : (8169392883688194672195812034227853530208139768068707755574758933728616969569528750202141296931459478469625910622201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (784562848826969861625520983261456343162320022649057117546297271795304139247561791066903068407623408431859066740345182336903817853076111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2774540602844754200274868779177660660407787710334507310381213653684596709826202224394015714647293273798649 : Int) * (1226417155516309557529 : Int) * (784562848826969861625520983261456343162320022649057117546297271795304139247561791066903068407623408431859066740345182336903817853076111441 : Int) = (3402744194005370183976424745980071576248494527608865355353003504602158654035319044269156028750375069087791863916073314227978321 : Int) * 8169392883688194672195812034227853530208139768068707755574758933728616969569528750202141296931459478469625910622201 * 96036861000222481961241 := rfl
  have hBridge15 : (q11EdgeS004G015082E0LogP5 * (q11EdgeS004G015082E0LogY ^ 2)) = N3.frac (3402744194005370183976424745980071576248494527608865355353003504602158654035319044269156028750375069087791863916073314227978321) (784562848826969861625520983261456343162320022649057117546297271795304139247561791066903068407623408431859066740345182336903817853076111441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (784562848826969861625520983261456343162320022649057117546297271795304139247561791066903068407623408431859066740345182336903817853076111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (784562848826969861625520983261456343162320022649057117546297271795304139247561791066903068407623408431859066740345182336903817853076111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3402744194005370183976424745980071576248494527608865355353003504602158654035319044269156028750375069087791863916073314227978321 : Int) * 784562848826969861625520983261456343162320022649057117546297271795304139247561791066903068407623408431859066740345182336903817853076111441 = (3402744194005370183976424745980071576248494527608865355353003504602158654035319044269156028750375069087791863916073314227978321 : Int) * 784562848826969861625520983261456343162320022649057117546297271795304139247561791066903068407623408431859066740345182336903817853076111441 := rfl
  have hBridge19 : (q11EdgeS004G015082E0LogP5 * (q11EdgeS004G015082E0LogY ^ 2)) = q11EdgeS004G015082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E0LogY ^ 2) 5 q11EdgeS004G015082E0LogP5 q11EdgeS004G015082E0LogP6 q11EdgeS004G015082E0LogP5_exact hBridge19
def q11EdgeS004G015082E0LogPositive : QI := ⟨((1773814799167 : Rat) / 1099511627776), ((1773814799171 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082E0LogPositive_exact : logPos q11EdgeS004G015082E0LogArgument q11EdgeS004G015082E0LogK = q11EdgeS004G015082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082E0LogArgument q11EdgeS004G015082E0LogK q11EdgeS004G015082E0LogDown q11EdgeS004G015082E0LogUp q11EdgeS004G015082E0LogY q11EdgeS004G015082E0LogH0 q11EdgeS004G015082E0LogP6 q11EdgeS004G015082E0LogPositive
    q11EdgeS004G015082E0LogDown_exact q11EdgeS004G015082E0LogUp_exact q11EdgeS004G015082E0LogY_exact q11EdgeS004G015082E0LogH0_exact q11EdgeS004G015082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082E0LogDown = N3.frac (172459192699) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G015082E0LogUp = N3.frac (1379673541593) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082E0LogY = N3.frac (35020239227) (309898146171) := rfl
  have hBridge7 : q11EdgeS004G015082E0LogH0 = N3.frac (1052902738511780361094323364471148028107497354704546429716884414414511911775852115504025206647968002186420736542040804) (1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795) := rfl
  have hBridge8 : q11EdgeS004G015082E0LogP6 = N3.frac (3402744194005370183976424745980071576248494527608865355353003504602158654035319044269156028750375069087791863916073314227978321) (784562848826969861625520983261456343162320022649057117546297271795304139247561791066903068407623408431859066740345182336903817853076111441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (172459192699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172459192698 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (309898146171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309898146170 rfl
  have hInt15 : (0 : Int) * 309898146171 ≤ (35020239227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35020239227 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G015082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35020239227 : Int) * (1052902738511780361094323364471148028107497354704546429716884414414511911775852115504025206647968002186420736542040804 : Int) * (324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945 : Int) = (36872905785445974203203647735475116283653877434022889873214034073904014290831459486724998418249950210009713244575809698875418508 : Int) * 309898146171 * 1048405420073318316265129211059241203043377936902150828632094063161839177761422856275941466439537299736935325196515795 := rfl
  have hBridge21 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogH0) = N3.frac (36872905785445974203203647735475116283653877434022889873214034073904014290831459486724998418249950210009713244575809698875418508) (324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (36872905785445974203203647735475116283653877434022889873214034073904014290831459486724998418249950210009713244575809698875418508 : Int) * (324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945 : Int) = (73745811570891948406407295470950232567307754868045779746428068147808028581662918973449996836499900420019426489151619397750837016 : Int) * 1 * 324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogH0)) = N3.frac (73745811570891948406407295470950232567307754868045779746428068147808028581662918973449996836499900420019426489151619397750837016) (324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (784562848826969861625520983261456343162320022649057117546297271795304139247561791066903068407623408431859066740345182336903817853076111441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (243134572406116482065037345334786442143651786758377533248690360794639677735942241883405689133674091236937494957971135818837466712600540185331303442411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35020239227 : Int) * (3402744194005370183976424745980071576248494527608865355353003504602158654035319044269156028750375069087791863916073314227978321 : Int) * (243134572406116482065037345334786442143651786758377533248690360794639677735942241883405689133674091236937494957971135818837466712600540185331303442411 : Int) = (119164915702353363165547396732384813174805249555462821030494547764136991524925201837574847504227424785431123739525116514734543617989797867 : Int) * 309898146171 * 784562848826969861625520983261456343162320022649057117546297271795304139247561791066903068407623408431859066740345182336903817853076111441 := rfl
  have hBridge31 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogP6) = N3.frac (119164915702353363165547396732384813174805249555462821030494547764136991524925201837574847504227424785431123739525116514734543617989797867) (243134572406116482065037345334786442143651786758377533248690360794639677735942241883405689133674091236937494957971135818837466712600540185331303442411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (309898146171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (35020239227 : Int) * (35020239227 : Int) * (96036861000222481961241 : Int) = (1226417155516309557529 : Int) * 309898146171 * 309898146171 := rfl
  have hBridge36 : (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) = N3.frac (1226417155516309557529) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G015082E0LogY ^ 2) = (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogY) := pow_two q11EdgeS004G015082E0LogY
  have hBridge38 : (q11EdgeS004G015082E0LogY ^ 2) = N3.frac (1226417155516309557529) (96036861000222481961241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 96036861000222481961241 - (1226417155516309557529 : Int) * 1) * (96036861000222481961241 : Int) = (94810443844706172403712 : Int) * 1 * 96036861000222481961241 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G015082E0LogY ^ 2)) = N3.frac (94810443844706172403712) (96036861000222481961241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (243134572406116482065037345334786442143651786758377533248690360794639677735942241883405689133674091236937494957971135818837466712600540185331303442411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (96036861000222481961241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (240029676977502954173830966913194599851676736564604039534670545411260626798248557863313982809882771854220179656039951151133956943788301861941676081152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (94810443844706172403712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (119164915702353363165547396732384813174805249555462821030494547764136991524925201837574847504227424785431123739525116514734543617989797867 : Int) * 96036861000222481961241 * (240029676977502954173830966913194599851676736564604039534670545411260626798248557863313982809882771854220179656039951151133956943788301861941676081152 : Int) = (119164915702353363165547396732384813174805249555462821030494547764136991524925201837574847504227424785431123739525116514734543617989797867 : Int) * 243134572406116482065037345334786442143651786758377533248690360794639677735942241883405689133674091236937494957971135818837466712600540185331303442411 * (94810443844706172403712 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogP6) / ((1 : Rat) - (q11EdgeS004G015082E0LogY ^ 2))) = N3.frac (119164915702353363165547396732384813174805249555462821030494547764136991524925201837574847504227424785431123739525116514734543617989797867) (240029676977502954173830966913194599851676736564604039534670545411260626798248557863313982809882771854220179656039951151133956943788301861941676081152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (240029676977502954173830966913194599851676736564604039534670545411260626798248557863313982809882771854220179656039951151133956943788301861941676081152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (120014838488751477086915483456597299925838368282302019767335272705630313399124278931656991404941385927110089828019975575566978471894150930970838040576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (119164915702353363165547396732384813174805249555462821030494547764136991524925201837574847504227424785431123739525116514734543617989797867 : Int) * (120014838488751477086915483456597299925838368282302019767335272705630313399124278931656991404941385927110089828019975575566978471894150930970838040576 : Int) = (119164915702353363165547396732384813174805249555462821030494547764136991524925201837574847504227424785431123739525116514734543617989797867 : Int) * 1 * 240029676977502954173830966913194599851676736564604039534670545411260626798248557863313982809882771854220179656039951151133956943788301861941676081152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogP6) / ((1 : Rat) - (q11EdgeS004G015082E0LogY ^ 2)))) = N3.frac (119164915702353363165547396732384813174805249555462821030494547764136991524925201837574847504227424785431123739525116514734543617989797867) (120014838488751477086915483456597299925838368282302019767335272705630313399124278931656991404941385927110089828019975575566978471894150930970838040576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G015082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G015082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G015082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G015082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1379673541593 : Int) * 137438953472 - (172459192699 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G015082E0LogUp - q11EdgeS004G015082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1379673541592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172459192699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1379673541592 : Int) = (1 : Int) * 1099511627776 * (172459192699 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G015082E0LogUp - q11EdgeS004G015082E0LogDown) / q11EdgeS004G015082E0LogDown) = N3.frac (1) (1379673541592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (120014838488751477086915483456597299925838368282302019767335272705630313399124278931656991404941385927110089828019975575566978471894150930970838040576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((73745811570891948406407295470950232567307754868045779746428068147808028581662918973449996836499900420019426489151619397750837016 : Int) * 120014838488751477086915483456597299925838368282302019767335272705630313399124278931656991404941385927110089828019975575566978471894150930970838040576 - (119164915702353363165547396732384813174805249555462821030494547764136991524925201837574847504227424785431123739525116514734543617989797867 : Int) * 324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945) * (46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760 : Int) = (10487809690040622142051793705588897681027460516902729738051452122468385529507019188338175727672390084799843110070483181742827905598614606536146925926293 : Int) * 324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945 * 120014838488751477086915483456597299925838368282302019767335272705630313399124278931656991404941385927110089828019975575566978471894150930970838040576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogP6) / ((1 : Rat) - (q11EdgeS004G015082E0LogY ^ 2))))) = N3.frac (10487809690040622142051793705588897681027460516902729738051452122468385529507019188338175727672390084799843110070483181742827905598614606536146925926293) (46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G015082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4406520158593112819524999726370807692665841273182513962786109923521773401132855166310114068117373808091867884043473300608948393981861887781502976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10487809690040622142051793705588897681027460516902729738051452122468385529507019188338175727672390084799843110070483181742827905598614606536146925926293 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760) * (4406520158593112819524999726370807692665841273182513962786109923521773401132855166310114068117373808091867884043473300608948393981861887781502976000000000000000000000 : Int) = (7108929521693591925874012132333538331090687544419257329475299256909166914843810550920318378339914037823931877490877815189608081221874322513308862107519174356067103109 : Int) * 46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogP6) / ((1 : Rat) - (q11EdgeS004G015082E0LogY ^ 2))))) + ((q11EdgeS004G015082E0LogK : Rat) * L2.lo)) = N3.frac (7108929521693591925874012132333538331090687544419257329475299256909166914843810550920318378339914037823931877490877815189608081221874322513308862107519174356067103109) (4406520158593112819524999726370807692665841273182513962786109923521773401132855166310114068117373808091867884043473300608948393981861887781502976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (120014838488751477086915483456597299925838368282302019767335272705630313399124278931656991404941385927110089828019975575566978471894150930970838040576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((73745811570891948406407295470950232567307754868045779746428068147808028581662918973449996836499900420019426489151619397750837016 : Int) * 120014838488751477086915483456597299925838368282302019767335272705630313399124278931656991404941385927110089828019975575566978471894150930970838040576 + (119164915702353363165547396732384813174805249555462821030494547764136991524925201837574847504227424785431123739525116514734543617989797867 : Int) * 324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945) * (46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760 : Int) = (10487809690132379127142605795226369176511396823047329780209158494661866331285404671812368133087322717378098227155265147022262245314960205121999070283883 : Int) * 324898896116349857110942619039038640081082625943699152415717457967548943939103872879142033277319821047483423255323271138820270945 * 120014838488751477086915483456597299925838368282302019767335272705630313399124278931656991404941385927110089828019975575566978471894150930970838040576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogP6) / ((1 : Rat) - (q11EdgeS004G015082E0LogY ^ 2))))) = N3.frac (10487809690132379127142605795226369176511396823047329780209158494661866331285404671812368133087322717378098227155265147022262245314960205121999070283883) (46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1379673541592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10487809690132379127142605795226369176511396823047329780209158494661866331285404671812368133087322717378098227155265147022262245314960205121999070283883 : Int) * 1379673541592 + (1 : Int) * 46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760) * (46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760 : Int) = (10487809690165869450342435172358827694731523012801615332210006230587188552365729728056315058276831270821259003073621477405871988693735574875534286637163 : Int) * 46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760 * 1379673541592 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogP6) / ((1 : Rat) - (q11EdgeS004G015082E0LogY ^ 2))))) + ((q11EdgeS004G015082E0LogUp - q11EdgeS004G015082E0LogDown) / q11EdgeS004G015082E0LogDown)) = N3.frac (10487809690165869450342435172358827694731523012801615332210006230587188552365729728056315058276831270821259003073621477405871988693735574875534286637163) (46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G015082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4406520158593112819524999726370807692665841273182513962786109923521773401132855166310114068117373808091867884043473300608948393981861887781502976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10487809690165869450342435172358827694731523012801615332210006230587188552365729728056315058276831270821259003073621477405871988693735574875534286637163 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760) * (4406520158593112819524999726370807692665841273182513962786109923521773401132855166310114068117373808091867884043473300608948393981861887781502976000000000000000000000 : Int) = (7108929521705536439994405207552336839835975193398488736173664435179142155368060457431765776708917989926477785120362293456030243493631100232098337942768931762001202811 : Int) * 46205712818169318678462461130789960471447771788686277610424079991667670658662847388687941690902433581937384583787690596593286711679248108423772645621760 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogP6) / ((1 : Rat) - (q11EdgeS004G015082E0LogY ^ 2))))) + ((q11EdgeS004G015082E0LogUp - q11EdgeS004G015082E0LogDown) / q11EdgeS004G015082E0LogDown)) + ((q11EdgeS004G015082E0LogK : Rat) * L2.hi)) = N3.frac (7108929521705536439994405207552336839835975193398488736173664435179142155368060457431765776708917989926477785120362293456030243493631100232098337942768931762001202811) (4406520158593112819524999726370807692665841273182513962786109923521773401132855166310114068117373808091867884043473300608948393981861887781502976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4406520158593112819524999726370807692665841273182513962786109923521773401132855166310114068117373808091867884043473300608948393981861887781502976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1773814799167 : Int) * 4406520158593112819524999726370807692665841273182513962786109923521773401132855166310114068117373808091867884043473300608948393981861887781502976000000000000000000000 ≤ (7108929521693591925874012132333538331090687544419257329475299256909166914843810550920318378339914037823931877490877815189608081221874322513308862107519174356067103109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2002957490915305149857250637574394608085343096788144179961114233844098527289224862206725175761541288060044553464065189743519448427237848831912333370897160861420355584 rfl
  have hInt114 : (7108929521693591925874012132333538331090687544419257329475299256909166914843810550920318378339914037823931877490877815189608081221874322513308862107519174356067103109 : Int) * 1099511627776 < ((1773814799167 : Int)+1) * 4406520158593112819524999726370807692665841273182513962786109923521773401132855166310114068117373808091867884043473300608948393981861887781502976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2403562667677807669667749088796413084580498176394369782824995689677674873843630304103388892355832520031823330579408110865428945554624038949590642629102839138579644415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogP6) / ((1 : Rat) - (q11EdgeS004G015082E0LogY ^ 2))))) + ((q11EdgeS004G015082E0LogK : Rat) * L2.lo))) = N3.frac (1773814799167) 1099511627776 := root129_rdn_cert (1773814799167 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4406520158593112819524999726370807692665841273182513962786109923521773401132855166310114068117373808091867884043473300608948393981861887781502976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1773814799171 : Int)-1) * 4406520158593112819524999726370807692665841273182513962786109923521773401132855166310114068117373808091867884043473300608948393981861887781502976000000000000000000000 < (7108929521705536439994405207552336839835975193398488736173664435179142155368060457431765776708917989926477785120362293456030243493631100232098337942768931762001202811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916529178642773662061807163954565828590648073542369289299684759313912633708009921780245851456808435246257091773571530937583007228476741360681370278610325992516878335 rfl
  have hInt118 : (7108929521705536439994405207552336839835975193398488736173664435179142155368060457431765776708917989926477785120362293456030243493631100232098337942768931762001202811 : Int) * 1099511627776 ≤ (1773814799171 : Int) * 4406520158593112819524999726370807692665841273182513962786109923521773401132855166310114068117373808091867884043473300608948393981861887781502976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2489990979950339157463192562416241864075193199640144673486425164207860767424845244529868216660565372845610792269901769671365386753385146420821605721389674007483121664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogP6) / ((1 : Rat) - (q11EdgeS004G015082E0LogY ^ 2))))) + ((q11EdgeS004G015082E0LogUp - q11EdgeS004G015082E0LogDown) / q11EdgeS004G015082E0LogDown)) + ((q11EdgeS004G015082E0LogK : Rat) * L2.hi))) = N3.frac (1773814799171) 1099511627776 := root129_rup_cert (1773814799171 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G015082E0LogPositive.lo = N3.frac (1773814799167) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G015082E0LogPositive.hi = N3.frac (1773814799171) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1773814799167 : Int) * 1099511627776 = (1773814799167 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogP6) / ((1 : Rat) - (q11EdgeS004G015082E0LogY ^ 2))))) + ((q11EdgeS004G015082E0LogK : Rat) * L2.lo))) = q11EdgeS004G015082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1773814799171 : Int) * 1099511627776 = (1773814799171 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082E0LogY * q11EdgeS004G015082E0LogP6) / ((1 : Rat) - (q11EdgeS004G015082E0LogY ^ 2))))) + ((q11EdgeS004G015082E0LogUp - q11EdgeS004G015082E0LogDown) / q11EdgeS004G015082E0LogDown)) + ((q11EdgeS004G015082E0LogK : Rat) * L2.hi))) = q11EdgeS004G015082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G015082E0LogValue : QI := ⟨((1773814799167 : Rat) / 1099511627776), ((1773814799171 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082E0LogValue_exact : logI q11EdgeS004G015082E0LogArgument = q11EdgeS004G015082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082E0LogArgument q11EdgeS004G015082E0LogK q11EdgeS004G015082E0LogPositive q11EdgeS004G015082E0LogValue q11EdgeS004G015082E0LogK_exact q11EdgeS004G015082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082E0LogArgument = N3.frac (151605951597017590032027055714515230401) (30205063298621724447301626660025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt7 : (0 : Int) * 30205063298621724447301626660025000000 < (151605951597017590032027055714515230401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151605951597017590032027055714515230400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082E0LogPositive.lo = N3.frac (1773814799167) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G015082E0LogPositive.hi = N3.frac (1773814799171) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G015082E0LogValue.lo = N3.frac (1773814799167) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G015082E0LogValue.hi = N3.frac (1773814799171) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1773814799167 : Int) * 1099511627776 = (1773814799167 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G015082E0LogPositive.lo = q11EdgeS004G015082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1773814799171 : Int) * 1099511627776 = (1773814799171 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G015082E0LogPositive.hi = q11EdgeS004G015082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082E0AtanMagnitude : Rat := ((11657912255774686049 : Rat) / 3962200579687500000)
def q11EdgeS004G015082E0AtanReduced : Rat := ((3962200579687500000 : Rat) / 11657912255774686049)
def q11EdgeS004G015082E0AtanRatio : Rat := ((4190890062975313951 : Rat) / 50593849602786244196)
def q11EdgeS004G015082E0AtanDown : Rat := ((91076927159 : Rat) / 1099511627776)
def q11EdgeS004G015082E0AtanUp : Rat := ((11384615895 : Rat) / 137438953472)
def q11EdgeS004G015082E0AtanIndex : Nat := 1
theorem q11EdgeS004G015082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082E0AtanArgument = q11EdgeS004G015082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082E0AtanArgument = N3.frac (11657912255774686049) (3962200579687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (0 : Int) * 3962200579687500000 ≤ (11657912255774686049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11657912255774686049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082E0AtanMagnitude = N3.frac (11657912255774686049) (3962200579687500000) := rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11657912255774686049 : Int) * 3962200579687500000 = (11657912255774686049 : Int) * 3962200579687500000 := rfl
  have hBridge11 : q11EdgeS004G015082E0AtanArgument = q11EdgeS004G015082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082E0AtanMagnitude = q11EdgeS004G015082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G015082E0AtanMagnitude = N3.frac (11657912255774686049) (3962200579687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (1 : Int) * 3962200579687500000 < (11657912255774686049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7695711676087186048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11657912255774686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11657912255774686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3962200579687500000 * (11657912255774686049 : Int) = (3962200579687500000 : Int) * 1 * (11657912255774686049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082E0AtanMagnitude) = N3.frac (3962200579687500000) (11657912255774686049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082E0AtanReduced = N3.frac (3962200579687500000) (11657912255774686049) := rfl
  have hInt14 : (11657912255774686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11657912255774686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3962200579687500000 : Int) * 11657912255774686049 = (3962200579687500000 : Int) * 11657912255774686049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082E0AtanMagnitude) = q11EdgeS004G015082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082E0AtanIndex_exact : atIdx q11EdgeS004G015082E0AtanReduced = q11EdgeS004G015082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G015082E0AtanReduced = N3.frac (3962200579687500000) (11657912255774686049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11657912255774686049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11657912255774686048 rfl
  have hInt12 : (1 : Int) * 11657912255774686049 ≤ (3962200579687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20039692381725313951 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11657912255774686049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11657912255774686048 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3962200579687500000 : Int) * 8 < (3 : Int) * 11657912255774686049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3276132129824058146 rfl
  have hBridge25 : q11EdgeS004G015082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G015082E0AtanIndex]
theorem q11EdgeS004G015082E0AtanRatio_exact : (q11EdgeS004G015082E0AtanReduced - (q11EdgeS004G015082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082E0AtanReduced * ((q11EdgeS004G015082E0AtanIndex : Rat) / 4)) = q11EdgeS004G015082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G015082E0AtanReduced = N3.frac (3962200579687500000) (11657912255774686049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G015082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G015082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G015082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11657912255774686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46631649023098744196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3962200579687500000 : Int) * 4 - (1 : Int) * 11657912255774686049) * (46631649023098744196 : Int) = (4190890062975313951 : Int) * 11657912255774686049 * 4 := rfl
  have hBridge16 : (q11EdgeS004G015082E0AtanReduced - ((q11EdgeS004G015082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (4190890062975313951) (46631649023098744196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11657912255774686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11657912255774686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3962200579687500000 : Int) * (1 : Int) * (11657912255774686049 : Int) = (990550144921875000 : Int) * 11657912255774686049 * 4 := rfl
  have hBridge22 : (q11EdgeS004G015082E0AtanReduced * ((q11EdgeS004G015082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (990550144921875000) (11657912255774686049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11657912255774686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11657912255774686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11657912255774686049 + (990550144921875000 : Int) * 1) * (11657912255774686049 : Int) = (12648462400696561049 : Int) * 1 * 11657912255774686049 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082E0AtanReduced * ((q11EdgeS004G015082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12648462400696561049) (11657912255774686049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46631649023098744196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11657912255774686049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50593849602786244196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12648462400696561049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4190890062975313951 : Int) * 11657912255774686049 * (50593849602786244196 : Int) = (4190890062975313951 : Int) * 46631649023098744196 * (12648462400696561049 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082E0AtanReduced - ((q11EdgeS004G015082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082E0AtanReduced * ((q11EdgeS004G015082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4190890062975313951) (50593849602786244196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082E0AtanRatio = N3.frac (4190890062975313951) (50593849602786244196) := rfl
  have hInt35 : (50593849602786244196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50593849602786244196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4190890062975313951 : Int) * 50593849602786244196 = (4190890062975313951 : Int) * 50593849602786244196 := rfl
  have hBridge38 : ((q11EdgeS004G015082E0AtanReduced - ((q11EdgeS004G015082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082E0AtanReduced * ((q11EdgeS004G015082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082E0AtanDown_exact : rdn q11EdgeS004G015082E0AtanRatio = q11EdgeS004G015082E0AtanDown := by
  have hBridge1 : q11EdgeS004G015082E0AtanRatio = N3.frac (4190890062975313951) (50593849602786244196) := rfl
  have hInt2 : 0 < (50593849602786244196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91076927159 : Int) * 50593849602786244196 ≤ (4190890062975313951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5886745882373383812 rfl
  have hInt4 : (4190890062975313951 : Int) * 1099511627776 < ((91076927159 : Int)+1) * 50593849602786244196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44707103720412860383 rfl
  have hBridge5 : (rdn q11EdgeS004G015082E0AtanRatio) = N3.frac (91076927159) 1099511627776 := root129_rdn_cert (91076927159 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91076927159 : Int) * 1099511627776 = (91076927159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082E0AtanRatio) = q11EdgeS004G015082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082E0AtanUp_exact : rup q11EdgeS004G015082E0AtanRatio = q11EdgeS004G015082E0AtanUp := by
  have hBridge1 : q11EdgeS004G015082E0AtanRatio = N3.frac (4190890062975313951) (50593849602786244196) := rfl
  have hInt2 : 0 < (50593849602786244196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91076927160 : Int)-1) * 50593849602786244196 < (4190890062975313951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5886745882373383811 rfl
  have hInt4 : (4190890062975313951 : Int) * 1099511627776 ≤ (91076927160 : Int) * 50593849602786244196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44707103720412860384 rfl
  have hBridge5 : (rup q11EdgeS004G015082E0AtanRatio) = N3.frac (91076927160) 1099511627776 := root129_rup_cert (91076927160 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082E0AtanUp = N3.frac (11384615895) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91076927160 : Int) * 137438953472 = (11384615895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082E0AtanRatio) = q11EdgeS004G015082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082E0AtanH0 : Rat := ((8927115345203797924982097023211892595888074295653711135296128789741893444300324183182905320627776311436911010452497061254933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G015082E0AtanH1 : Rat := ((2456957926729030285285031272548950751016786424163256547750197895177032539255830324794297954262186747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G015082E0AtanH2 : Rat := ((1218455894372544671432022462632502425274505696897872375578261667518073237493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G015082E0AtanH3 : Rat := ((143920837270391923793462664940790999998293287793055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G015082E0AtanH4 : Rat := ((13223528955814388795466407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G015082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082E0AtanP1 : Rat := ((8295006660725791811281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G015082E0AtanP2 : Rat := ((68807135501485251417225490016242554718860961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G015082E0AtanP3 : Rat := ((570755647290282255902340057298311260210857565008233110617390301041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G015082E0AtanP4 : Rat := ((4734421895919752041035408622975367653434999158945632625493395973986972471829869249843521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G015082E0AtanP5 : Rat := ((39272061161340374649145330720689589564317148021181907927350867707700382807329185723808097204171193832412560401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G015082E0AtanP6 : Rat := ((325762008913749082644583124526381069691050311499155965837104045701132967504923965700353608219024958494682635233978118839496605683681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G015082E0AtanH6_exact : hsum (-q11EdgeS004G015082E0AtanDown ^ 2) 6 0 = q11EdgeS004G015082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge8 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (-8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082E0AtanH5_exact : hsum (-q11EdgeS004G015082E0AtanDown ^ 2) 5 1 = q11EdgeS004G015082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge8 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (-8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8295006660725791811281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH6)) = q11EdgeS004G015082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082E0AtanDown ^ 2) 5 0 q11EdgeS004G015082E0AtanH6 q11EdgeS004G015082E0AtanH5 q11EdgeS004G015082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dd475d2c3e60619c : q11EdgeS004G015082E0AtanH4 = N3.frac (13223528955814388795466407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanH4_exact : hsum (-q11EdgeS004G015082E0AtanDown ^ 2) 4 2 = q11EdgeS004G015082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge8 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (-8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E0AtanH4 = N3.frac (13223528955814388795466407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd475d2c3e60619c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8295006660725791811281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8295006660725791811281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH5) = N3.frac (-8295006660725791811281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8295006660725791811281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13223528955814388795466407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH5)) = N3.frac (13223528955814388795466407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13223528955814388795466407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13223528955814388795466407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH5)) = q11EdgeS004G015082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082E0AtanDown ^ 2) 4 1 q11EdgeS004G015082E0AtanH5 q11EdgeS004G015082E0AtanH4 q11EdgeS004G015082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f471ebb869da5a62 : q11EdgeS004G015082E0AtanH3 = N3.frac (143920837270391923793462664940790999998293287793055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanH3_exact : hsum (-q11EdgeS004G015082E0AtanDown ^ 2) 3 3 = q11EdgeS004G015082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge8 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (-8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E0AtanH3 = N3.frac (143920837270391923793462664940790999998293287793055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f471ebb869da5a62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082E0AtanH4 = N3.frac (13223528955814388795466407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd475d2c3e60619c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8295006660725791811281 : Int) * (13223528955814388795466407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-109689260766780729814590499731574135377719137367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH4) = N3.frac (-109689260766780729814590499731574135377719137367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-109689260766780729814590499731574135377719137367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143920837270391923793462664940790999998293287793055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH4)) = N3.frac (143920837270391923793462664940790999998293287793055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143920837270391923793462664940790999998293287793055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143920837270391923793462664940790999998293287793055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH4)) = q11EdgeS004G015082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082E0AtanDown ^ 2) 3 2 q11EdgeS004G015082E0AtanH4 q11EdgeS004G015082E0AtanH3 q11EdgeS004G015082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1fb78d4502057688 : q11EdgeS004G015082E0AtanH2 = N3.frac (1218455894372544671432022462632502425274505696897872375578261667518073237493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanH2_exact : hsum (-q11EdgeS004G015082E0AtanDown ^ 2) 2 4 = q11EdgeS004G015082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge8 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (-8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E0AtanH2 = N3.frac (1218455894372544671432022462632502425274505696897872375578261667518073237493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fb78d4502057688
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082E0AtanH3 = N3.frac (143920837270391923793462664940790999998293287793055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f471ebb869da5a62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8295006660725791811281 : Int) * (143920837270391923793462664940790999998293287793055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1193824303775133793840541076468021238788128727386312480002285995542453455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH3) = N3.frac (-1193824303775133793840541076468021238788128727386312480002285995542453455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1193824303775133793840541076468021238788128727386312480002285995542453455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218455894372544671432022462632502425274505696897872375578261667518073237493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH3)) = N3.frac (1218455894372544671432022462632502425274505696897872375578261667518073237493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218455894372544671432022462632502425274505696897872375578261667518073237493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218455894372544671432022462632502425274505696897872375578261667518073237493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH3)) = q11EdgeS004G015082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082E0AtanDown ^ 2) 2 3 q11EdgeS004G015082E0AtanH3 q11EdgeS004G015082E0AtanH2 q11EdgeS004G015082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_456fb944d2c6aace : q11EdgeS004G015082E0AtanH1 = N3.frac (2456957926729030285285031272548950751016786424163256547750197895177032539255830324794297954262186747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanH1_exact : hsum (-q11EdgeS004G015082E0AtanDown ^ 2) 1 5 = q11EdgeS004G015082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge8 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (-8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E0AtanH1 = N3.frac (2456957926729030285285031272548950751016786424163256547750197895177032539255830324794297954262186747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_456fb944d2c6aace
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082E0AtanH2 = N3.frac (1218455894372544671432022462632502425274505696897872375578261667518073237493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fb78d4502057688
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8295006660725791811281 : Int) * (1218455894372544671432022462632502425274505696897872375578261667518073237493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10107099759620859881218798076881941349337299158677401538635161857631244020809510482223256149558533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH2) = N3.frac (-10107099759620859881218798076881941349337299158677401538635161857631244020809510482223256149558533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10107099759620859881218798076881941349337299158677401538635161857631244020809510482223256149558533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456957926729030285285031272548950751016786424163256547750197895177032539255830324794297954262186747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH2)) = N3.frac (2456957926729030285285031272548950751016786424163256547750197895177032539255830324794297954262186747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456957926729030285285031272548950751016786424163256547750197895177032539255830324794297954262186747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456957926729030285285031272548950751016786424163256547750197895177032539255830324794297954262186747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH2)) = q11EdgeS004G015082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082E0AtanDown ^ 2) 1 4 q11EdgeS004G015082E0AtanH2 q11EdgeS004G015082E0AtanH1 q11EdgeS004G015082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cf72d90c42754141 : q11EdgeS004G015082E0AtanH0 = N3.frac (8927115345203797924982097023211892595888074295653711135296128789741893444300324183182905320627776311436911010452497061254933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanH0_exact : hsum (-q11EdgeS004G015082E0AtanDown ^ 2) 0 6 = q11EdgeS004G015082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge8 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (-8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E0AtanH0 = N3.frac (8927115345203797924982097023211892595888074295653711135296128789741893444300324183182905320627776311436911010452497061254933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf72d90c42754141
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082E0AtanH1 = N3.frac (2456957926729030285285031272548950751016786424163256547750197895177032539255830324794297954262186747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_456fb944d2c6aace
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8295006660725791811281 : Int) * (2456957926729030285285031272548950751016786424163256547750197895177032539255830324794297954262186747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-20380482367340338175662907778543548664356276499548336662105880671450565988030556208815828487901274488493480433073003292907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH1) = N3.frac (-20380482367340338175662907778543548664356276499548336662105880671450565988030556208815828487901274488493480433073003292907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-20380482367340338175662907778543548664356276499548336662105880671450565988030556208815828487901274488493480433073003292907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8927115345203797924982097023211892595888074295653711135296128789741893444300324183182905320627776311436911010452497061254933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH1)) = N3.frac (8927115345203797924982097023211892595888074295653711135296128789741893444300324183182905320627776311436911010452497061254933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8927115345203797924982097023211892595888074295653711135296128789741893444300324183182905320627776311436911010452497061254933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8927115345203797924982097023211892595888074295653711135296128789741893444300324183182905320627776311436911010452497061254933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082E0AtanDown ^ 2)) * q11EdgeS004G015082E0AtanH1)) = q11EdgeS004G015082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082E0AtanDown ^ 2) 0 5 q11EdgeS004G015082E0AtanH1 q11EdgeS004G015082E0AtanH0 q11EdgeS004G015082E0AtanH1_exact hBridge33
theorem q11EdgeS004G015082E0AtanP0_exact : (q11EdgeS004G015082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G015082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f5677bb65b474f75 : q11EdgeS004G015082E0AtanP1 = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanP1_exact : (q11EdgeS004G015082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G015082E0AtanP1 = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5677bb65b474f75
  have hBridge2 : q11EdgeS004G015082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge10 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8295006660725791811281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E0AtanP0 * (q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8295006660725791811281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8295006660725791811281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082E0AtanP0 * (q11EdgeS004G015082E0AtanDown ^ 2)) = q11EdgeS004G015082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E0AtanDown ^ 2) 0 q11EdgeS004G015082E0AtanP0 q11EdgeS004G015082E0AtanP1 q11EdgeS004G015082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ebc5f369b691234a : q11EdgeS004G015082E0AtanP2 = N3.frac (68807135501485251417225490016242554718860961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanP2_exact : (q11EdgeS004G015082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G015082E0AtanP2 = N3.frac (68807135501485251417225490016242554718860961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ebc5f369b691234a
  have hBridge2 : q11EdgeS004G015082E0AtanP1 = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5677bb65b474f75
  have hBridge3 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge10 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8295006660725791811281 : Int) * (8295006660725791811281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (68807135501485251417225490016242554718860961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E0AtanP1 * (q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (68807135501485251417225490016242554718860961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68807135501485251417225490016242554718860961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (68807135501485251417225490016242554718860961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082E0AtanP1 * (q11EdgeS004G015082E0AtanDown ^ 2)) = q11EdgeS004G015082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E0AtanDown ^ 2) 1 q11EdgeS004G015082E0AtanP1 q11EdgeS004G015082E0AtanP2 q11EdgeS004G015082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0be9575a4b52e38d : q11EdgeS004G015082E0AtanP3 = N3.frac (570755647290282255902340057298311260210857565008233110617390301041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanP3_exact : (q11EdgeS004G015082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G015082E0AtanP3 = N3.frac (570755647290282255902340057298311260210857565008233110617390301041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0be9575a4b52e38d
  have hBridge2 : q11EdgeS004G015082E0AtanP2 = N3.frac (68807135501485251417225490016242554718860961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ebc5f369b691234a
  have hBridge3 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge10 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68807135501485251417225490016242554718860961 : Int) * (8295006660725791811281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (570755647290282255902340057298311260210857565008233110617390301041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E0AtanP2 * (q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (570755647290282255902340057298311260210857565008233110617390301041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (570755647290282255902340057298311260210857565008233110617390301041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (570755647290282255902340057298311260210857565008233110617390301041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082E0AtanP2 * (q11EdgeS004G015082E0AtanDown ^ 2)) = q11EdgeS004G015082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E0AtanDown ^ 2) 2 q11EdgeS004G015082E0AtanP2 q11EdgeS004G015082E0AtanP3 q11EdgeS004G015082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d0fb31e7f53fa33d : q11EdgeS004G015082E0AtanP4 = N3.frac (4734421895919752041035408622975367653434999158945632625493395973986972471829869249843521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanP4_exact : (q11EdgeS004G015082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G015082E0AtanP4 = N3.frac (4734421895919752041035408622975367653434999158945632625493395973986972471829869249843521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0fb31e7f53fa33d
  have hBridge2 : q11EdgeS004G015082E0AtanP3 = N3.frac (570755647290282255902340057298311260210857565008233110617390301041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0be9575a4b52e38d
  have hBridge3 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge10 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (570755647290282255902340057298311260210857565008233110617390301041 : Int) * (8295006660725791811281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4734421895919752041035408622975367653434999158945632625493395973986972471829869249843521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E0AtanP3 * (q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (4734421895919752041035408622975367653434999158945632625493395973986972471829869249843521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4734421895919752041035408622975367653434999158945632625493395973986972471829869249843521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4734421895919752041035408622975367653434999158945632625493395973986972471829869249843521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082E0AtanP3 * (q11EdgeS004G015082E0AtanDown ^ 2)) = q11EdgeS004G015082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E0AtanDown ^ 2) 3 q11EdgeS004G015082E0AtanP3 q11EdgeS004G015082E0AtanP4 q11EdgeS004G015082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0afa56e4b4384bdd : q11EdgeS004G015082E0AtanP5 = N3.frac (39272061161340374649145330720689589564317148021181907927350867707700382807329185723808097204171193832412560401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanP5_exact : (q11EdgeS004G015082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G015082E0AtanP5 = N3.frac (39272061161340374649145330720689589564317148021181907927350867707700382807329185723808097204171193832412560401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0afa56e4b4384bdd
  have hBridge2 : q11EdgeS004G015082E0AtanP4 = N3.frac (4734421895919752041035408622975367653434999158945632625493395973986972471829869249843521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0fb31e7f53fa33d
  have hBridge3 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge10 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4734421895919752041035408622975367653434999158945632625493395973986972471829869249843521 : Int) * (8295006660725791811281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (39272061161340374649145330720689589564317148021181907927350867707700382807329185723808097204171193832412560401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E0AtanP4 * (q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (39272061161340374649145330720689589564317148021181907927350867707700382807329185723808097204171193832412560401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39272061161340374649145330720689589564317148021181907927350867707700382807329185723808097204171193832412560401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (39272061161340374649145330720689589564317148021181907927350867707700382807329185723808097204171193832412560401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082E0AtanP4 * (q11EdgeS004G015082E0AtanDown ^ 2)) = q11EdgeS004G015082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E0AtanDown ^ 2) 4 q11EdgeS004G015082E0AtanP4 q11EdgeS004G015082E0AtanP5 q11EdgeS004G015082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0a113bf3421ff652 : q11EdgeS004G015082E0AtanP6 = N3.frac (325762008913749082644583124526381069691050311499155965837104045701132967504923965700353608219024958494682635233978118839496605683681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanP6_exact : (q11EdgeS004G015082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G015082E0AtanP6 = N3.frac (325762008913749082644583124526381069691050311499155965837104045701132967504923965700353608219024958494682635233978118839496605683681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0a113bf3421ff652
  have hBridge2 : q11EdgeS004G015082E0AtanP5 = N3.frac (39272061161340374649145330720689589564317148021181907927350867707700382807329185723808097204171193832412560401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0afa56e4b4384bdd
  have hBridge3 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91076927159 : Int) * (91076927159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8295006660725791811281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E0AtanDown ^ 2) = (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanDown) := pow_two q11EdgeS004G015082E0AtanDown
  have hBridge10 : (q11EdgeS004G015082E0AtanDown ^ 2) = N3.frac (8295006660725791811281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39272061161340374649145330720689589564317148021181907927350867707700382807329185723808097204171193832412560401 : Int) * (8295006660725791811281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (325762008913749082644583124526381069691050311499155965837104045701132967504923965700353608219024958494682635233978118839496605683681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E0AtanP5 * (q11EdgeS004G015082E0AtanDown ^ 2)) = N3.frac (325762008913749082644583124526381069691050311499155965837104045701132967504923965700353608219024958494682635233978118839496605683681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325762008913749082644583124526381069691050311499155965837104045701132967504923965700353608219024958494682635233978118839496605683681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (325762008913749082644583124526381069691050311499155965837104045701132967504923965700353608219024958494682635233978118839496605683681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082E0AtanP5 * (q11EdgeS004G015082E0AtanDown ^ 2)) = q11EdgeS004G015082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E0AtanDown ^ 2) 5 q11EdgeS004G015082E0AtanP5 q11EdgeS004G015082E0AtanP6 q11EdgeS004G015082E0AtanP5_exact hBridge19
def q11EdgeS004G015082E0AtanSeries : QI := ⟨((12777989331536532676474573641332218156695576787257298260534151778742812771390336674978730842750044598511237975856055320990899179106055804470854224323304228713201 : Rat) / (45045 * 2 ^ 520)), ((12777989331677357448884663570139823616626056543656696692933047871547037843324836241173818156063169403847307378928799089939263068875297077153646562028561776184591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G015082E0AtanShifted : QI := ⟨((4830811470492445794696250820372364908616415094328192454860443796291484767824379728650758020594592008227249731523927129548088322543009734803293754331474515549934457941450159649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4830811470505875891581866621173469337340879461040192328009438032846506079021724811192614796451494342650689720812861740809200173483320263361364366061545085894089521294452066783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G015082E0AtanPositive : QI := ⟨((18330561507954621038391102006691929119588553352891734229878344293826111075162976841415991151248393008835987105184991353601029041976411832045739405917069858249395398437693945377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18330561507968051135350442747459374403580389784550533704933137850863137313081459353795793100534819625921785545128336141241571738259985332303115113307695132358594053553327573471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G015082E0AtanValue : QI := ⟨((170860308015 : Rat) / 137438953472), ((683441232061 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_83bb83f2438540cf : q11EdgeS004G015082E0AtanSeries.lo = N3.frac (12777989331536532676474573641332218156695576787257298260534151778742812771390336674978730842750044598511237975856055320990899179106055804470854224323304228713201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b2a055b87967ff6 : q11EdgeS004G015082E0AtanSeries.hi = N3.frac (12777989331677357448884663570139823616626056543656696692933047871547037843324836241173818156063169403847307378928799089939263068875297077153646562028561776184591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanSeries_exact : atser q11EdgeS004G015082E0AtanRatio = q11EdgeS004G015082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082E0AtanRatio q11EdgeS004G015082E0AtanDown q11EdgeS004G015082E0AtanUp q11EdgeS004G015082E0AtanH0 q11EdgeS004G015082E0AtanP6 q11EdgeS004G015082E0AtanSeries
    q11EdgeS004G015082E0AtanDown_exact q11EdgeS004G015082E0AtanUp_exact q11EdgeS004G015082E0AtanH0_exact q11EdgeS004G015082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082E0AtanDown = N3.frac (91076927159) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082E0AtanUp = N3.frac (11384615895) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G015082E0AtanH0 = N3.frac (8927115345203797924982097023211892595888074295653711135296128789741893444300324183182905320627776311436911010452497061254933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf72d90c42754141
  have hBridge7 : q11EdgeS004G015082E0AtanP6 = N3.frac (325762008913749082644583124526381069691050311499155965837104045701132967504923965700353608219024958494682635233978118839496605683681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0a113bf3421ff652
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (91076927159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91076927159 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G015082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (91076927159 : Int) * (8927115345203797924982097023211892595888074295653711135296128789741893444300324183182905320627776311436911010452497061254933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (813054234035117443623749796962140274178229565542033279357392715678005255637280249351835640660809523268885242722947162477577093970425347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanH0) = N3.frac (813054234035117443623749796962140274178229565542033279357392715678005255637280249351835640660809523268885242722947162477577093970425347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (91076927159 : Int) * (325762008913749082644583124526381069691050311499155965837104045701132967504923965700353608219024958494682635233978118839496605683681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (29669402757007033913623768318409835058128291854612887990526217629826294365219473997924519996306959862823208658027192051344677968080359831992279 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanP6) = N3.frac (29669402757007033913623768318409835058128291854612887990526217629826294365219473997924519996306959862823208658027192051344677968080359831992279) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (29669402757007033913623768318409835058128291854612887990526217629826294365219473997924519996306959862823208658027192051344677968080359831992279 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (29669402757007033913623768318409835058128291854612887990526217629826294365219473997924519996306959862823208658027192051344677968080359831992279 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanP6) / (13 : Rat)) = N3.frac (29669402757007033913623768318409835058128291854612887990526217629826294365219473997924519996306959862823208658027192051344677968080359831992279) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((813054234035117443623749796962140274178229565542033279357392715678005255637280249351835640660809523268885242722947162477577093970425347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (29669402757007033913623768318409835058128291854612887990526217629826294365219473997924519996306959862823208658027192051344677968080359831992279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12777989331536532676474573641332218156695576787257298260534151778742812771390336674978730842750044598511237975856055320990899179106055804470854224323304228713201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanH0) - ((q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanP6) / (13 : Rat))) = N3.frac (12777989331536532676474573641332218156695576787257298260534151778742812771390336674978730842750044598511237975856055320990899179106055804470854224323304228713201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((813054234035117443623749796962140274178229565542033279357392715678005255637280249351835640660809523268885242722947162477577093970425347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (29669402757007033913623768318409835058128291854612887990526217629826294365219473997924519996306959862823208658027192051344677968080359831992279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12777989331536738285435679700077239569410023367414251089596704246056587118078511371198681813704850215434812383087904685826899307546971623089173021216939935206671 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanH0) + ((q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanP6) / (13 : Rat))) = N3.frac (12777989331536738285435679700077239569410023367414251089596704246056587118078511371198681813704850215434812383087904685826899307546971623089173021216939935206671) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11384615895 : Int) * 1099511627776 - (91076927159 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G015082E0AtanUp - q11EdgeS004G015082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12777989331536738285435679700077239569410023367414251089596704246056587118078511371198681813704850215434812383087904685826899307546971623089173021216939935206671 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12777989331677357448884663570139823616626056543656696692933047871547037843324836241173818156063169403847307378928799089939263068875297077153646562028561776184591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanH0) + ((q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G015082E0AtanUp - q11EdgeS004G015082E0AtanDown)) = N3.frac (12777989331677357448884663570139823616626056543656696692933047871547037843324836241173818156063169403847307378928799089939263068875297077153646562028561776184591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G015082E0AtanSeries.lo = N3.frac (12777989331536532676474573641332218156695576787257298260534151778742812771390336674978730842750044598511237975856055320990899179106055804470854224323304228713201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83bb83f2438540cf
  have hBridge52 : q11EdgeS004G015082E0AtanSeries.hi = N3.frac (12777989331677357448884663570139823616626056543656696692933047871547037843324836241173818156063169403847307378928799089939263068875297077153646562028561776184591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b2a055b87967ff6
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12777989331536532676474573641332218156695576787257298260534151778742812771390336674978730842750044598511237975856055320990899179106055804470854224323304228713201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12777989331536532676474573641332218156695576787257298260534151778742812771390336674978730842750044598511237975856055320990899179106055804470854224323304228713201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanH0) - ((q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanP6) / (13 : Rat))) = q11EdgeS004G015082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12777989331677357448884663570139823616626056543656696692933047871547037843324836241173818156063169403847307378928799089939263068875297077153646562028561776184591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12777989331677357448884663570139823616626056543656696692933047871547037843324836241173818156063169403847307378928799089939263068875297077153646562028561776184591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanH0) + ((q11EdgeS004G015082E0AtanDown * q11EdgeS004G015082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G015082E0AtanUp - q11EdgeS004G015082E0AtanDown)) = q11EdgeS004G015082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b0281c534a4a7f8b : q11EdgeS004G015082E0AtanShifted.lo = N3.frac (4830811470492445794696250820372364908616415094328192454860443796291484767824379728650758020594592008227249731523927129548088322543009734803293754331474515549934457941450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e05dc06cbab1ce14 : q11EdgeS004G015082E0AtanShifted.hi = N3.frac (4830811470505875891581866621173469337340879461040192328009438032846506079021724811192614796451494342650689720812861740809200173483320263361364366061545085894089521294452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanShifted_exact : atanS q11EdgeS004G015082E0AtanReduced = q11EdgeS004G015082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082E0AtanReduced q11EdgeS004G015082E0AtanRatio q11EdgeS004G015082E0AtanIndex q11EdgeS004G015082E0AtanSeries q11EdgeS004G015082E0AtanShifted
    q11EdgeS004G015082E0AtanIndex_exact q11EdgeS004G015082E0AtanRatio_exact q11EdgeS004G015082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082E0AtanSeries.lo = N3.frac (12777989331536532676474573641332218156695576787257298260534151778742812771390336674978730842750044598511237975856055320990899179106055804470854224323304228713201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83bb83f2438540cf
  have hBridge9 : q11EdgeS004G015082E0AtanSeries.hi = N3.frac (12777989331677357448884663570139823616626056543656696692933047871547037843324836241173818156063169403847307378928799089939263068875297077153646562028561776184591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b2a055b87967ff6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12777989331536532676474573641332218156695576787257298260534151778742812771390336674978730842750044598511237975856055320990899179106055804470854224323304228713201 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4830811470492445794696250820372364908616415094328192454860443796291484767824379728650758020594592008227249731523927129548088322543009734803293754331474515549934457941450159649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G015082E0AtanSeries.lo) = N3.frac (4830811470492445794696250820372364908616415094328192454860443796291484767824379728650758020594592008227249731523927129548088322543009734803293754331474515549934457941450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12777989331677357448884663570139823616626056543656696692933047871547037843324836241173818156063169403847307378928799089939263068875297077153646562028561776184591 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4830811470505875891581866621173469337340879461040192328009438032846506079021724811192614796451494342650689720812861740809200173483320263361364366061545085894089521294452066783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G015082E0AtanSeries.hi) = N3.frac (4830811470505875891581866621173469337340879461040192328009438032846506079021724811192614796451494342650689720812861740809200173483320263361364366061545085894089521294452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082E0AtanShifted.lo = N3.frac (4830811470492445794696250820372364908616415094328192454860443796291484767824379728650758020594592008227249731523927129548088322543009734803293754331474515549934457941450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0281c534a4a7f8b
  have hBridge21 : q11EdgeS004G015082E0AtanShifted.hi = N3.frac (4830811470505875891581866621173469337340879461040192328009438032846506079021724811192614796451494342650689720812861740809200173483320263361364366061545085894089521294452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e05dc06cbab1ce14
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4830811470492445794696250820372364908616415094328192454860443796291484767824379728650758020594592008227249731523927129548088322543009734803293754331474515549934457941450159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4830811470492445794696250820372364908616415094328192454860443796291484767824379728650758020594592008227249731523927129548088322543009734803293754331474515549934457941450159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G015082E0AtanSeries.lo) = q11EdgeS004G015082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4830811470505875891581866621173469337340879461040192328009438032846506079021724811192614796451494342650689720812861740809200173483320263361364366061545085894089521294452066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4830811470505875891581866621173469337340879461040192328009438032846506079021724811192614796451494342650689720812861740809200173483320263361364366061545085894089521294452066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G015082E0AtanSeries.hi) = q11EdgeS004G015082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c13aae8d0b55860c : q11EdgeS004G015082E0AtanPositive.lo = N3.frac (18330561507954621038391102006691929119588553352891734229878344293826111075162976841415991151248393008835987105184991353601029041976411832045739405917069858249395398437693945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16374ab8cf71df37 : q11EdgeS004G015082E0AtanPositive.hi = N3.frac (18330561507968051135350442747459374403580389784550533704933137850863137313081459353795793100534819625921785545128336141241571738259985332303115113307695132358594053553327573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E0AtanPositive_exact : atanP q11EdgeS004G015082E0AtanMagnitude = q11EdgeS004G015082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082E0AtanMagnitude q11EdgeS004G015082E0AtanReduced q11EdgeS004G015082E0AtanShifted q11EdgeS004G015082E0AtanPositive
    q11EdgeS004G015082E0AtanReduced_exact q11EdgeS004G015082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082E0AtanMagnitude = N3.frac (11657912255774686049) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (1 : Int) * 3962200579687500000 < (11657912255774686049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7695711676087186048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082E0AtanShifted.lo = N3.frac (4830811470492445794696250820372364908616415094328192454860443796291484767824379728650758020594592008227249731523927129548088322543009734803293754331474515549934457941450159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0281c534a4a7f8b
  have hBridge24 : q11EdgeS004G015082E0AtanShifted.hi = N3.frac (4830811470505875891581866621173469337340879461040192328009438032846506079021724811192614796451494342650689720812861740809200173483320263361364366061545085894089521294452066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e05dc06cbab1ce14
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4830811470505875891581866621173469337340879461040192328009438032846506079021724811192614796451494342650689720812861740809200173483320263361364366061545085894089521294452066783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18330561507954621038391102006691929119588553352891734229878344293826111075162976841415991151248393008835987105184991353601029041976411832045739405917069858249395398437693945377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082E0AtanShifted.hi) = N3.frac (18330561507954621038391102006691929119588553352891734229878344293826111075162976841415991151248393008835987105184991353601029041976411832045739405917069858249395398437693945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4830811470492445794696250820372364908616415094328192454860443796291484767824379728650758020594592008227249731523927129548088322543009734803293754331474515549934457941450159649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18330561507968051135350442747459374403580389784550533704933137850863137313081459353795793100534819625921785545128336141241571738259985332303115113307695132358594053553327573471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082E0AtanShifted.lo) = N3.frac (18330561507968051135350442747459374403580389784550533704933137850863137313081459353795793100534819625921785545128336141241571738259985332303115113307695132358594053553327573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082E0AtanPositive.lo = N3.frac (18330561507954621038391102006691929119588553352891734229878344293826111075162976841415991151248393008835987105184991353601029041976411832045739405917069858249395398437693945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c13aae8d0b55860c
  have hBridge46 : q11EdgeS004G015082E0AtanPositive.hi = N3.frac (18330561507968051135350442747459374403580389784550533704933137850863137313081459353795793100534819625921785545128336141241571738259985332303115113307695132358594053553327573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16374ab8cf71df37
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18330561507954621038391102006691929119588553352891734229878344293826111075162976841415991151248393008835987105184991353601029041976411832045739405917069858249395398437693945377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18330561507954621038391102006691929119588553352891734229878344293826111075162976841415991151248393008835987105184991353601029041976411832045739405917069858249395398437693945377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082E0AtanShifted.hi) = q11EdgeS004G015082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18330561507968051135350442747459374403580389784550533704933137850863137313081459353795793100534819625921785545128336141241571738259985332303115113307695132358594053553327573471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18330561507968051135350442747459374403580389784550533704933137850863137313081459353795793100534819625921785545128336141241571738259985332303115113307695132358594053553327573471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082E0AtanShifted.lo) = q11EdgeS004G015082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082E0AtanValue_exact : atanI q11EdgeS004G015082E0AtanArgument = q11EdgeS004G015082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082E0AtanArgument q11EdgeS004G015082E0AtanMagnitude q11EdgeS004G015082E0AtanPositive q11EdgeS004G015082E0AtanValue
    q11EdgeS004G015082E0AtanMagnitude_exact q11EdgeS004G015082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082E0AtanArgument = N3.frac (11657912255774686049) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (0 : Int) * 3962200579687500000 ≤ (11657912255774686049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11657912255774686049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082E0AtanPositive.lo = N3.frac (18330561507954621038391102006691929119588553352891734229878344293826111075162976841415991151248393008835987105184991353601029041976411832045739405917069858249395398437693945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c13aae8d0b55860c
  have hBridge10 : q11EdgeS004G015082E0AtanPositive.hi = N3.frac (18330561507968051135350442747459374403580389784550533704933137850863137313081459353795793100534819625921785545128336141241571738259985332303115113307695132358594053553327573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16374ab8cf71df37
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1366882464120 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18330561507954621038391102006691929119588553352891734229878344293826111075162976841415991151248393008835987105184991353601029041976411832045739405917069858249395398437693945377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1062928723854041225479719073620204682117188875443671745686428382445622415104843224411124705383739842912373302358471577867891964472008741108509531887925264072957197164899991552 rfl
  have hInt13 : (18330561507954621038391102006691929119588553352891734229878344293826111075162976841415991151248393008835987105184991353601029041976411832045739405917069858249395398437693945377 : Int) * 1099511627776 < ((1366882464120 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13682059269414129827994693915739715699042675220957313598541057585143412270800013308060565425498295432973795766294122761993127167638932011900208820638418927927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G015082E0AtanPositive.lo) = N3.frac (1366882464120) 1099511627776 := root129_rdn_cert (1366882464120 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1366882464122 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18330561507968051135350442747459374403580389784550533704933137850863137313081459353795793100534819625921785545128336141241571738259985332303115113307695132358594053553327573471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1084488499540116141052713755138954369663315430513057090876760771028748911706099496356165988881000721774608910364023600786757790486186971165659797612782733213317128443444330495 rfl
  have hInt17 : (18330561507968051135350442747459374403580389784550533704933137850863137313081459353795793100534819625921785545128336141241571738259985332303115113307695132358594053553327573471 : Int) * 1099511627776 ≤ (1366882464122 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13660499493728054912421699234220966011496548665887928253350725196560285774198757036115524142001034554111560158288570739074261341624753781843058554913561458786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G015082E0AtanPositive.hi) = N3.frac (1366882464122) 1099511627776 := root129_rup_cert (1366882464122 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082E0AtanValue.lo = N3.frac (170860308015) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G015082E0AtanValue.hi = N3.frac (683441232061) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1366882464120 : Int) * 137438953472 = (170860308015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082E0AtanPositive.lo) = q11EdgeS004G015082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1366882464122 : Int) * 549755813888 = (683441232061 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082E0AtanPositive.hi) = q11EdgeS004G015082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082E0 : EV := ⟨⟨((534459129797 : Rat) / 1099511627776), ((133614782451 : Rat) / 274877906944)⟩, ⟨((1773814799167 : Rat) / 2199023255552), ((1773814799171 : Rat) / 2199023255552)⟩, ⟨((170860308015 : Rat) / 137438953472), ((683441232061 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G015082E0AtU_exact : edge q11EdgeS004G015082E0U q11EdgeS004G015082Y = q11EdgeS004G015082E0 := by
  refine q11Edge082_exact q11EdgeS004G015082E0U q11EdgeS004G015082Y q11EdgeS004G015082E0LogArgument q11EdgeS004G015082E0AtanArgument q11EdgeS004G015082E0LogValue q11EdgeS004G015082E0AtanValue q11EdgeS004G015082E0
    q11EdgeS004G015082E0LogArgument_exact q11EdgeS004G015082E0AtanArgument_exact q11EdgeS004G015082E0LogValue_exact q11EdgeS004G015082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082E0U = N3.frac (11657912255774686049) (5495913327066005000) := rfl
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
  have hInt17 : 0 < (5495913327066005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5495913327066004999 rfl
  have hInt18 : (0 : Int) * 5495913327066005000 ≤ (11657912255774686049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11657912255774686049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082E0LogValue.lo = N3.frac (1773814799167) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G015082E0LogValue.hi = N3.frac (1773814799171) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1773814799167 : Int) * (2199023255552 : Int) = (1773814799167 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.lo) = N3.frac (1773814799167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1773814799171 : Int) * (2199023255552 : Int) = (1773814799171 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.hi) = N3.frac (1773814799171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082E0AtanValue.lo = N3.frac (170860308015) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G015082E0AtanValue.hi = N3.frac (683441232061) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1773814799167 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-425208456385 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.lo) - (1 : Rat)) = N3.frac (-425208456385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2417128243343262014297341952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11657912255774686049 : Int) * (-425208456385 : Int) * (2417128243343262014297341952000 : Int) = (-991408574989945511450656894573 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.lo) - (1 : Rat))) = N3.frac (-991408574989945511450656894573) (2417128243343262014297341952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (37767628802238468973395968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (170860308015 : Int) * (37767628802238468973395968 : Int) = (33849140573130890122265625 : Int) * 1099182665413201 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082E0AtanValue.lo) = N3.frac (33849140573130890122265625) (37767628802238468973395968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2417128243343262014297341952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (37767628802238468973395968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2417128243343262014297341952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-991408574989945511450656894573 : Int) * 37767628802238468973395968 + (33849140573130890122265625 : Int) * 2417128243343262014297341952000) * (2417128243343262014297341952000 : Int) = (1174936421690431456374343105427 : Int) * 2417128243343262014297341952000 * 37767628802238468973395968 := rfl
  have hBridge57 : ((q11EdgeS004G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082E0AtanValue.lo)) = N3.frac (1174936421690431456374343105427) (2417128243343262014297341952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1773814799171 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-425208456381 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.hi) - (1 : Rat)) = N3.frac (-425208456381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11657912255774686049 : Int) * (-425208456381 : Int) * (12085641216716310071486709760000 : Int) = (-4957042874903095908230185728669 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.hi) - (1 : Rat))) = N3.frac (-4957042874903095908230185728669) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (683441232061 : Int) * (151070515208953875893583872 : Int) = (135396562292721670518046875 : Int) * 1099182665413201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082E0AtanValue.hi) = N3.frac (135396562292721670518046875) (151070515208953875893583872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4957042874903095908230185728669 : Int) * 151070515208953875893583872 + (135396562292721670518046875 : Int) * 12085641216716310071486709760000) * (12085641216716310071486709760000 : Int) = (5874682108514637733213564271331 : Int) * 12085641216716310071486709760000 * 151070515208953875893583872 := rfl
  have hBridge77 : ((q11EdgeS004G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082E0AtanValue.hi)) = N3.frac (5874682108514637733213564271331) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2417128243343262014297341952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (534459129797 : Int) * 2417128243343262014297341952000 ≤ (1174936421690431456374343105427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1163970037185566974702205796352 rfl
  have hInt80 : (1174936421690431456374343105427 : Int) * 1099511627776 < ((534459129797 : Int)+1) * 2417128243343262014297341952000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253158206157695039595136155647 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082E0AtanValue.lo))) = N3.frac (534459129797) 1099511627776 := root129_rdn_cert (534459129797 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12085641216716310071486709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((534459129804 : Int)-1) * 12085641216716310071486709760000 < (5874682108514637733213564271331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2003985644685250604716162809855 rfl
  have hInt84 : (5874682108514637733213564271331 : Int) * 1099511627776 ≤ (534459129804 : Int) * 12085641216716310071486709760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10081655572031059466770546950144 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082E0AtanValue.hi))) = N3.frac (534459129804) 1099511627776 := root129_rup_cert (534459129804 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082E0.g.lo = N3.frac (534459129797) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (534459129797 : Int) * 1099511627776 = (534459129797 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082E0AtanValue.lo))) = q11EdgeS004G015082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082E0.g.hi = N3.frac (133614782451) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (534459129804 : Int) * 274877906944 = (133614782451 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082E0AtanValue.hi))) = q11EdgeS004G015082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082E0.l.lo = N3.frac (1773814799167) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1773814799167 : Int) * 2199023255552 = (1773814799167 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.lo) = q11EdgeS004G015082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082E0.l.hi = N3.frac (1773814799171) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1773814799171 : Int) * 2199023255552 = (1773814799171 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E0LogValue.hi) = q11EdgeS004G015082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082E0.a.lo = N3.frac (170860308015) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (170860308015 : Int) * 137438953472 = (170860308015 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G015082E0AtanValue.lo = q11EdgeS004G015082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082E0.a.hi = N3.frac (683441232061) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (683441232061 : Int) * 549755813888 = (683441232061 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G015082E0AtanValue.hi = q11EdgeS004G015082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082E0_exact : edge (q11EdgeS004G015082X) q11EdgeS004G015082Y = q11EdgeS004G015082E0 := by
  rw [q11EdgeS004G015082E0U_exact]
  exact q11EdgeS004G015082E0AtU_exact

end Li2Lean.P0.Q11Data
end
