/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G015.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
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
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G015082F01U : Rat := ((846754164719945029 : Rat) / 390560945858605000)
def q11EdgeS005G015082F01LogArgument : Rat := ((891071134992710608894522356781810841 : Rat) / 152537852429968186100652546025000000)
def q11EdgeS005G015082F01AtanArgument : Rat := ((44566008669470791 : Rat) / 21959325250000000)
theorem q11EdgeS005G015082F01U_exact : q11EdgeS005G015082X + frequencyEdge 1 = q11EdgeS005G015082F01U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 2 + (3 : Int) * 390560945858605000) * (390560945858605000 : Int) = (846754164719945029 : Int) * 390560945858605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X + frequencyEdge 1) = N3.frac (846754164719945029) (390560945858605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082F01U = N3.frac (846754164719945029) (390560945858605000) := by simp only [q11EdgeS005G015082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (846754164719945029 : Int) * 390560945858605000 = (846754164719945029 : Int) * 390560945858605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X + frequencyEdge 1) = q11EdgeS005G015082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082F01LogArgument_exact : q11EdgeS005G015082F01U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082F01LogArgument := by
  have hBridge1 : q11EdgeS005G015082F01U = N3.frac (846754164719945029) (390560945858605000) := by simp only [q11EdgeS005G015082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (846754164719945029 : Int) * (846754164719945029 : Int) * (152537852429968186100652546025000000 : Int) = (716992615470571798832022356781810841 : Int) * 390560945858605000 * 390560945858605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F01U * q11EdgeS005G015082F01U) = N3.frac (716992615470571798832022356781810841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01U ^ 2) = (q11EdgeS005G015082F01U * q11EdgeS005G015082F01U) := pow_two q11EdgeS005G015082F01U
  have hBridge8 : (q11EdgeS005G015082F01U ^ 2) = N3.frac (716992615470571798832022356781810841) (152537852429968186100652546025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83445435950000 : Int) * (83445435950000 : Int) * (6101514097198727444026101841 : Int) = (6963140780885552402500000000 : Int) * 78112189171721 * 78112189171721 := by decide +kernel
  have hBridge14 : (q11EdgeS005G015082Y * q11EdgeS005G015082Y) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G015082Y ^ 2) = (q11EdgeS005G015082Y * q11EdgeS005G015082Y) := pow_two q11EdgeS005G015082Y
  have hBridge16 : (q11EdgeS005G015082Y ^ 2) = N3.frac (6963140780885552402500000000) (6101514097198727444026101841) := hBridge15.trans hBridge14
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6101514097198727444026101841 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((716992615470571798832022356781810841 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 152537852429968186100652546025000000) * (152537852429968186100652546025000000 : Int) = (891071134992710608894522356781810841 : Int) * 152537852429968186100652546025000000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082F01U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (891071134992710608894522356781810841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082F01LogArgument = N3.frac (891071134992710608894522356781810841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (891071134992710608894522356781810841 : Int) * 152537852429968186100652546025000000 = (891071134992710608894522356781810841 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082F01U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082F01AtanArgument_exact : q11EdgeS005G015082F01U / q11EdgeS005G015082Y = q11EdgeS005G015082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G015082F01U = N3.frac (846754164719945029) (390560945858605000) := by simp only [q11EdgeS005G015082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21959325250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (846754164719945029 : Int) * 78112189171721 * (21959325250000000 : Int) = (44566008669470791 : Int) * 390560945858605000 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F01U / q11EdgeS005G015082Y) = N3.frac (44566008669470791) (21959325250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082F01AtanArgument = N3.frac (44566008669470791) (21959325250000000) := by simp only [q11EdgeS005G015082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (21959325250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (21959325250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (44566008669470791 : Int) * 21959325250000000 = (44566008669470791 : Int) * 21959325250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082F01U / q11EdgeS005G015082Y) = q11EdgeS005G015082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082F01LogK : Int := 3
def q11EdgeS005G015082F01LogDown : Rat := ((200717202831 : Rat) / 274877906944)
def q11EdgeS005G015082F01LogUp : Rat := ((802868811325 : Rat) / 1099511627776)
def q11EdgeS005G015082F01LogY : Rat := ((-74160704113 : Rat) / 475595109775)
theorem q11EdgeS005G015082F01LogK_exact : logRed q11EdgeS005G015082F01LogArgument = q11EdgeS005G015082F01LogK := by
  have hBridge1 : q11EdgeS005G015082F01LogArgument = N3.frac (891071134992710608894522356781810841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (152537852429968186100652546025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (32795819076317560712529247723950761 : Int) * 891071134992710608894522356781810841 + (-191581350214476556613900237624283372 : Int) * 152537852429968186100652546025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082F01LogArgument.num = (891071134992710608894522356781810841 : Int) ∧ q11EdgeS005G015082F01LogArgument.den = (152537852429968186100652546025000000 : Nat) := N3.canonical hInt2 (32795819076317560712529247723950761) (-191581350214476556613900237624283372) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 119 ≤ 891071134992710608894522356781810841 := by decide +kernel
  have hInt6 : (891071134992710608894522356781810841 : Nat) < 2 ^ (119 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 891071134992710608894522356781810841 = 119 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 152537852429968186100652546025000000 := by decide +kernel
  have hInt9 : (152537852429968186100652546025000000 : Nat) < 2 ^ (116 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 152537852429968186100652546025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1220302819439745488805220368200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (891071134992710608894522356781810841 : Int) * 1 * (1220302819439745488805220368200000000 : Int) = (891071134992710608894522356781810841 : Int) * 152537852429968186100652546025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F01LogArgument / pow2z (3 : Int)) = N3.frac (891071134992710608894522356781810841) (1220302819439745488805220368200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (1220302819439745488805220368200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (891071134992710608894522356781810841 : Int) * 3 ≤ (4 : Int) * 1220302819439745488805220368200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1220302819439745488805220368200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1220302819439745488805220368200000000 ≤ (891071134992710608894522356781810841 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G015082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (119 : Int) - 116 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 891071134992710608894522356781810841 : Int) - (Nat.log2 152537852429968186100652546025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G015082F01LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G015082F01LogDown_exact : rdn (q11EdgeS005G015082F01LogArgument / pow2z q11EdgeS005G015082F01LogK) = q11EdgeS005G015082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G015082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G015082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F01LogArgument = N3.frac (891071134992710608894522356781810841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1220302819439745488805220368200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (891071134992710608894522356781810841 : Int) * 1 * (1220302819439745488805220368200000000 : Int) = (891071134992710608894522356781810841 : Int) * 152537852429968186100652546025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F01LogArgument / pow2z q11EdgeS005G015082F01LogK) = N3.frac (891071134992710608894522356781810841) (1220302819439745488805220368200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1220302819439745488805220368200000000 : Nat) := by decide +kernel
  have hInt17 : (802868811324 : Int) * 1220302819439745488805220368200000000 ≤ (891071134992710608894522356781810841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (891071134992710608894522356781810841 : Int) * 1099511627776 < ((802868811324 : Int)+1) * 1220302819439745488805220368200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082F01LogArgument / pow2z q11EdgeS005G015082F01LogK)) = N3.frac (802868811324) 1099511627776 := root129_rdn_cert (802868811324 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082F01LogDown = N3.frac (200717202831) (274877906944) := by simp only [q11EdgeS005G015082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (802868811324 : Int) * 274877906944 = (200717202831 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082F01LogArgument / pow2z q11EdgeS005G015082F01LogK)) = q11EdgeS005G015082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082F01LogUp_exact : rup (q11EdgeS005G015082F01LogArgument / pow2z q11EdgeS005G015082F01LogK) = q11EdgeS005G015082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G015082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G015082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F01LogArgument = N3.frac (891071134992710608894522356781810841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1220302819439745488805220368200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (891071134992710608894522356781810841 : Int) * 1 * (1220302819439745488805220368200000000 : Int) = (891071134992710608894522356781810841 : Int) * 152537852429968186100652546025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F01LogArgument / pow2z q11EdgeS005G015082F01LogK) = N3.frac (891071134992710608894522356781810841) (1220302819439745488805220368200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1220302819439745488805220368200000000 : Nat) := by decide +kernel
  have hInt17 : ((802868811325 : Int)-1) * 1220302819439745488805220368200000000 < (891071134992710608894522356781810841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (891071134992710608894522356781810841 : Int) * 1099511627776 ≤ (802868811325 : Int) * 1220302819439745488805220368200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082F01LogArgument / pow2z q11EdgeS005G015082F01LogK)) = N3.frac (802868811325) 1099511627776 := root129_rup_cert (802868811325 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082F01LogUp = N3.frac (802868811325) (1099511627776) := by simp only [q11EdgeS005G015082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (802868811325 : Int) * 1099511627776 = (802868811325 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082F01LogArgument / pow2z q11EdgeS005G015082F01LogK)) = q11EdgeS005G015082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082F01LogY_exact : logCoordinate q11EdgeS005G015082F01LogDown = q11EdgeS005G015082F01LogY := by
  have hBridge1 : q11EdgeS005G015082F01LogDown = N3.frac (200717202831) (274877906944) := by simp only [q11EdgeS005G015082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((200717202831 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-74160704113 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082F01LogDown - (1 : Rat)) = N3.frac (-74160704113) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((200717202831 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (475595109775 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082F01LogDown + (1 : Rat)) = N3.frac (475595109775) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-74160704113 : Int) * 274877906944 * (475595109775 : Int) = (-74160704113 : Int) * 274877906944 * (475595109775 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082F01LogDown - (1 : Rat)) / (q11EdgeS005G015082F01LogDown + (1 : Rat))) = N3.frac (-74160704113) (475595109775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082F01LogDown = ((q11EdgeS005G015082F01LogDown - (1 : Rat)) / (q11EdgeS005G015082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082F01LogDown = N3.frac (-74160704113) (475595109775) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-74160704113 : Int) * 475595109775 = (-74160704113 : Int) * 475595109775 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082F01LogDown = q11EdgeS005G015082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082F01LogH0 : Rat := ((413680104824446483118498532841030769373787666708981961557385652354379513692007230074191465855099793626068435931495343612 : Rat) / 410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125)
def q11EdgeS005G015082F01LogH1 : Rat := ((613637214084471394371469606326877807420554682523994330041211880207192265179799246460550651729223 : Rat) / 1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125)
def q11EdgeS005G015082F01LogH2 : Rat := ((1632331938355512334894360327423756325354999019259201040422354904624640992 : Rat) / 8019688819342552219419246819816253189072048544942133944363921829345703125)
def q11EdgeS005G015082F01LogH3 : Rat := ((5162755496771943421727772236036280615204057789743 : Rat) / 35455429953714101285279479800579386037484208203125)
def q11EdgeS005G015082F01LogH4 : Rat := ((2537596083171660722107796 : Rat) / 22392880135747535754511875)
def q11EdgeS005G015082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082F01LogP1 : Rat := ((5499810034535935116769 : Rat) / 226190708441894300550625)
def q11EdgeS005G015082F01LogP2 : Rat := ((30247910415982163821845442169678201664999361 : Rat) / 51162236585446033600691890044126098178187890625)
def q11EdgeS005G015082F01LogP3 : Rat := ((166357761229562735953225003573644928430515915951873636757845384609 : Rat) / 11572422538733841586463559624554477906308872359223858505575644775390625)
def q11EdgeS005G015082F01LogP4 : Rat := ((914936084533282278818034555221920992147735143358168483859449661793315923483272130408321 : Rat) / 2617574452425152615432114742229717221545622850158609017997875379720139180014986865386962890625)
def q11EdgeS005G015082F01LogP5 : Rat := ((5031974658675164461298328399933429934025286157450872249547313276835975196382554621367954871321500910784234849 : Rat) / 592071019793448818886239809738320437390786797531439658624526177485109755929874559506276076585313650932407379150390625)
def q11EdgeS005G015082F01LogP6 : Rat := ((27674904721312206577124474385787241495551058521988132763104538056125957205651206798885821124750525025547684591504163621163134082881 : Rat) / 133920963414995011273563669703825470719975826504347237826259118580763555213073587463454043126015708904022915963460129114465773105621337890625)
theorem q11EdgeS005G015082F01LogH6_exact : hsum (q11EdgeS005G015082F01LogY ^ 2) 6 0 = q11EdgeS005G015082F01LogH6 := by
  have hBridge1 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge8 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082F01LogH5_exact : hsum (q11EdgeS005G015082F01LogY ^ 2) 5 1 = q11EdgeS005G015082F01LogH5 := by
  have hBridge1 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge8 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5499810034535935116769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 226190708441894300550625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH6)) = q11EdgeS005G015082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F01LogY ^ 2) 5 0 q11EdgeS005G015082F01LogH6 q11EdgeS005G015082F01LogH5 q11EdgeS005G015082F01LogH6_exact hBridge32
theorem q11EdgeS005G015082F01LogH4_exact : hsum (q11EdgeS005G015082F01LogY ^ 2) 4 2 = q11EdgeS005G015082F01LogH4 := by
  have hBridge1 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge8 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F01LogH4 = N3.frac (2537596083171660722107796) (22392880135747535754511875) := by simp only [q11EdgeS005G015082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2488097792860837306056875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5499810034535935116769 : Int) * (1 : Int) * (2488097792860837306056875 : Int) = (5499810034535935116769 : Int) * 226190708441894300550625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH5) = N3.frac (5499810034535935116769) (2488097792860837306056875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2488097792860837306056875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22392880135747535754511875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2488097792860837306056875 + (5499810034535935116769 : Int) * 9) * (22392880135747535754511875 : Int) = (2537596083171660722107796 : Int) * 9 * 2488097792860837306056875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH5)) = N3.frac (2537596083171660722107796) (22392880135747535754511875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22392880135747535754511875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22392880135747535754511875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2537596083171660722107796 : Int) * 22392880135747535754511875 = (2537596083171660722107796 : Int) * 22392880135747535754511875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH5)) = q11EdgeS005G015082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F01LogY ^ 2) 4 1 q11EdgeS005G015082F01LogH5 q11EdgeS005G015082F01LogH4 q11EdgeS005G015082F01LogH5_exact hBridge32
theorem q11EdgeS005G015082F01LogH3_exact : hsum (q11EdgeS005G015082F01LogY ^ 2) 3 3 = q11EdgeS005G015082F01LogH3 := by
  have hBridge1 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge8 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F01LogH3 = N3.frac (5162755496771943421727772236036280615204057789743) (35455429953714101285279479800579386037484208203125) := by simp only [q11EdgeS005G015082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F01LogH4 = N3.frac (2537596083171660722107796) (22392880135747535754511875) := by simp only [q11EdgeS005G015082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22392880135747535754511875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5065061421959157326468497114368483719640601171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5499810034535935116769 : Int) * (2537596083171660722107796 : Int) * (5065061421959157326468497114368483719640601171875 : Int) = (13956296401826585037039303095399556509065231124 : Int) * 226190708441894300550625 * 22392880135747535754511875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH4) = N3.frac (13956296401826585037039303095399556509065231124) (5065061421959157326468497114368483719640601171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5065061421959157326468497114368483719640601171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35455429953714101285279479800579386037484208203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5065061421959157326468497114368483719640601171875 + (13956296401826585037039303095399556509065231124 : Int) * 7) * (35455429953714101285279479800579386037484208203125 : Int) = (5162755496771943421727772236036280615204057789743 : Int) * 7 * 5065061421959157326468497114368483719640601171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH4)) = N3.frac (5162755496771943421727772236036280615204057789743) (35455429953714101285279479800579386037484208203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35455429953714101285279479800579386037484208203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35455429953714101285279479800579386037484208203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5162755496771943421727772236036280615204057789743 : Int) * 35455429953714101285279479800579386037484208203125 = (5162755496771943421727772236036280615204057789743 : Int) * 35455429953714101285279479800579386037484208203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH4)) = q11EdgeS005G015082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F01LogY ^ 2) 3 2 q11EdgeS005G015082F01LogH4 q11EdgeS005G015082F01LogH3 q11EdgeS005G015082F01LogH4_exact hBridge32
theorem q11EdgeS005G015082F01LogH2_exact : hsum (q11EdgeS005G015082F01LogY ^ 2) 2 4 = q11EdgeS005G015082F01LogH2 := by
  have hBridge1 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge8 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F01LogH2 = N3.frac (1632331938355512334894360327423756325354999019259201040422354904624640992) (8019688819342552219419246819816253189072048544942133944363921829345703125) := by simp only [q11EdgeS005G015082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F01LogH3 = N3.frac (5162755496771943421727772236036280615204057789743) (35455429953714101285279479800579386037484208203125) := by simp only [q11EdgeS005G015082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35455429953714101285279479800579386037484208203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8019688819342552219419246819816253189072048544942133944363921829345703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5499810034535935116769 : Int) * (5162755496771943421727772236036280615204057789743 : Int) * (8019688819342552219419246819816253189072048544942133944363921829345703125 : Int) = (28394174487001891010510963460505687540589310270774251549570538755500367 : Int) * 226190708441894300550625 * 35455429953714101285279479800579386037484208203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH3) = N3.frac (28394174487001891010510963460505687540589310270774251549570538755500367) (8019688819342552219419246819816253189072048544942133944363921829345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8019688819342552219419246819816253189072048544942133944363921829345703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8019688819342552219419246819816253189072048544942133944363921829345703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8019688819342552219419246819816253189072048544942133944363921829345703125 + (28394174487001891010510963460505687540589310270774251549570538755500367 : Int) * 5) * (8019688819342552219419246819816253189072048544942133944363921829345703125 : Int) = (1632331938355512334894360327423756325354999019259201040422354904624640992 : Int) * 5 * 8019688819342552219419246819816253189072048544942133944363921829345703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH3)) = N3.frac (1632331938355512334894360327423756325354999019259201040422354904624640992) (8019688819342552219419246819816253189072048544942133944363921829345703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8019688819342552219419246819816253189072048544942133944363921829345703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8019688819342552219419246819816253189072048544942133944363921829345703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1632331938355512334894360327423756325354999019259201040422354904624640992 : Int) * 8019688819342552219419246819816253189072048544942133944363921829345703125 = (1632331938355512334894360327423756325354999019259201040422354904624640992 : Int) * 8019688819342552219419246819816253189072048544942133944363921829345703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH3)) = q11EdgeS005G015082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F01LogY ^ 2) 2 3 q11EdgeS005G015082F01LogH3 q11EdgeS005G015082F01LogH2 q11EdgeS005G015082F01LogH3_exact hBridge32
theorem q11EdgeS005G015082F01LogH1_exact : hsum (q11EdgeS005G015082F01LogY ^ 2) 1 5 = q11EdgeS005G015082F01LogH1 := by
  have hBridge1 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge8 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F01LogH1 = N3.frac (613637214084471394371469606326877807420554682523994330041211880207192265179799246460550651729223) (1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125) := by simp only [q11EdgeS005G015082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F01LogH2 = N3.frac (1632331938355512334894360327423756325354999019259201040422354904624640992) (8019688819342552219419246819816253189072048544942133944363921829345703125) := by simp only [q11EdgeS005G015082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8019688819342552219419246819816253189072048544942133944363921829345703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5499810034535935116769 : Int) * (1632331938355512334894360327423756325354999019259201040422354904624640992 : Int) * (1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 : Int) = (8977515574261140206651100871813129243515804137355646883702667491840114596337280556162223994848 : Int) * 226190708441894300550625 * 8019688819342552219419246819816253189072048544942133944363921829345703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH2) = N3.frac (8977515574261140206651100871813129243515804137355646883702667491840114596337280556162223994848) (1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 + (8977515574261140206651100871813129243515804137355646883702667491840114596337280556162223994848 : Int) * 3) * (1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 : Int) = (613637214084471394371469606326877807420554682523994330041211880207192265179799246460550651729223 : Int) * 3 * 1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH2)) = N3.frac (613637214084471394371469606326877807420554682523994330041211880207192265179799246460550651729223) (1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (613637214084471394371469606326877807420554682523994330041211880207192265179799246460550651729223 : Int) * 1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 = (613637214084471394371469606326877807420554682523994330041211880207192265179799246460550651729223 : Int) * 1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH2)) = q11EdgeS005G015082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F01LogY ^ 2) 1 4 q11EdgeS005G015082F01LogH2 q11EdgeS005G015082F01LogH1 q11EdgeS005G015082F01LogH2_exact hBridge32
theorem q11EdgeS005G015082F01LogH0_exact : hsum (q11EdgeS005G015082F01LogY ^ 2) 0 6 = q11EdgeS005G015082F01LogH0 := by
  have hBridge1 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge8 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F01LogH0 = N3.frac (413680104824446483118498532841030769373787666708981961557385652354379513692007230074191465855099793626068435931495343612) (410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125) := by simp only [q11EdgeS005G015082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F01LogH1 = N3.frac (613637214084471394371469606326877807420554682523994330041211880207192265179799246460550651729223) (1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125) := by simp only [q11EdgeS005G015082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5499810034535935116769 : Int) * (613637214084471394371469606326877807420554682523994330041211880207192265179799246460550651729223 : Int) * (410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 : Int) = (3374888107586451630334344692374706261972416019694278130589011357198452832604160336342144781477433529910122180274640487 : Int) * 226190708441894300550625 * 1813979095530630762494455516365194034531116635159916049472527638146056451750385897713165283203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH1) = N3.frac (3374888107586451630334344692374706261972416019694278130589011357198452832604160336342144781477433529910122180274640487) (410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 + (3374888107586451630334344692374706261972416019694278130589011357198452832604160336342144781477433529910122180274640487 : Int) * 1) * (410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 : Int) = (413680104824446483118498532841030769373787666708981961557385652354379513692007230074191465855099793626068435931495343612 : Int) * 1 * 410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH1)) = N3.frac (413680104824446483118498532841030769373787666708981961557385652354379513692007230074191465855099793626068435931495343612) (410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (413680104824446483118498532841030769373787666708981961557385652354379513692007230074191465855099793626068435931495343612 : Int) * 410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 = (413680104824446483118498532841030769373787666708981961557385652354379513692007230074191465855099793626068435931495343612 : Int) * 410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082F01LogY ^ 2) * q11EdgeS005G015082F01LogH1)) = q11EdgeS005G015082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F01LogY ^ 2) 0 5 q11EdgeS005G015082F01LogH1 q11EdgeS005G015082F01LogH0 q11EdgeS005G015082F01LogH1_exact hBridge32
theorem q11EdgeS005G015082F01LogP0_exact : (q11EdgeS005G015082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082F01LogP0 := by
  have hBridge1 : q11EdgeS005G015082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082F01LogP1_exact : (q11EdgeS005G015082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082F01LogP1 := by
  have hBridge1 : q11EdgeS005G015082F01LogP1 = N3.frac (5499810034535935116769) (226190708441894300550625) := by simp only [q11EdgeS005G015082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge10 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5499810034535935116769 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 1 * 226190708441894300550625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F01LogP0 * (q11EdgeS005G015082F01LogY ^ 2)) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5499810034535935116769 : Int) * 226190708441894300550625 = (5499810034535935116769 : Int) * 226190708441894300550625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F01LogP0 * (q11EdgeS005G015082F01LogY ^ 2)) = q11EdgeS005G015082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F01LogY ^ 2) 0 q11EdgeS005G015082F01LogP0 q11EdgeS005G015082F01LogP1 q11EdgeS005G015082F01LogP0_exact hBridge19
theorem q11EdgeS005G015082F01LogP2_exact : (q11EdgeS005G015082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082F01LogP2 := by
  have hBridge1 : q11EdgeS005G015082F01LogP2 = N3.frac (30247910415982163821845442169678201664999361) (51162236585446033600691890044126098178187890625) := by simp only [q11EdgeS005G015082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F01LogP1 = N3.frac (5499810034535935116769) (226190708441894300550625) := by simp only [q11EdgeS005G015082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge10 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge9.trans hBridge8
  have hInt11 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51162236585446033600691890044126098178187890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5499810034535935116769 : Int) * (5499810034535935116769 : Int) * (51162236585446033600691890044126098178187890625 : Int) = (30247910415982163821845442169678201664999361 : Int) * 226190708441894300550625 * 226190708441894300550625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F01LogP1 * (q11EdgeS005G015082F01LogY ^ 2)) = N3.frac (30247910415982163821845442169678201664999361) (51162236585446033600691890044126098178187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51162236585446033600691890044126098178187890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51162236585446033600691890044126098178187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30247910415982163821845442169678201664999361 : Int) * 51162236585446033600691890044126098178187890625 = (30247910415982163821845442169678201664999361 : Int) * 51162236585446033600691890044126098178187890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F01LogP1 * (q11EdgeS005G015082F01LogY ^ 2)) = q11EdgeS005G015082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F01LogY ^ 2) 1 q11EdgeS005G015082F01LogP1 q11EdgeS005G015082F01LogP2 q11EdgeS005G015082F01LogP1_exact hBridge19
theorem q11EdgeS005G015082F01LogP3_exact : (q11EdgeS005G015082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082F01LogP3 := by
  have hBridge1 : q11EdgeS005G015082F01LogP3 = N3.frac (166357761229562735953225003573644928430515915951873636757845384609) (11572422538733841586463559624554477906308872359223858505575644775390625) := by simp only [q11EdgeS005G015082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F01LogP2 = N3.frac (30247910415982163821845442169678201664999361) (51162236585446033600691890044126098178187890625) := by simp only [q11EdgeS005G015082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge10 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge9.trans hBridge8
  have hInt11 : (51162236585446033600691890044126098178187890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11572422538733841586463559624554477906308872359223858505575644775390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30247910415982163821845442169678201664999361 : Int) * (5499810034535935116769 : Int) * (11572422538733841586463559624554477906308872359223858505575644775390625 : Int) = (166357761229562735953225003573644928430515915951873636757845384609 : Int) * 51162236585446033600691890044126098178187890625 * 226190708441894300550625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F01LogP2 * (q11EdgeS005G015082F01LogY ^ 2)) = N3.frac (166357761229562735953225003573644928430515915951873636757845384609) (11572422538733841586463559624554477906308872359223858505575644775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11572422538733841586463559624554477906308872359223858505575644775390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11572422538733841586463559624554477906308872359223858505575644775390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (166357761229562735953225003573644928430515915951873636757845384609 : Int) * 11572422538733841586463559624554477906308872359223858505575644775390625 = (166357761229562735953225003573644928430515915951873636757845384609 : Int) * 11572422538733841586463559624554477906308872359223858505575644775390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F01LogP2 * (q11EdgeS005G015082F01LogY ^ 2)) = q11EdgeS005G015082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F01LogY ^ 2) 2 q11EdgeS005G015082F01LogP2 q11EdgeS005G015082F01LogP3 q11EdgeS005G015082F01LogP2_exact hBridge19
theorem q11EdgeS005G015082F01LogP4_exact : (q11EdgeS005G015082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082F01LogP4 := by
  have hBridge1 : q11EdgeS005G015082F01LogP4 = N3.frac (914936084533282278818034555221920992147735143358168483859449661793315923483272130408321) (2617574452425152615432114742229717221545622850158609017997875379720139180014986865386962890625) := by simp only [q11EdgeS005G015082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F01LogP3 = N3.frac (166357761229562735953225003573644928430515915951873636757845384609) (11572422538733841586463559624554477906308872359223858505575644775390625) := by simp only [q11EdgeS005G015082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge10 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge9.trans hBridge8
  have hInt11 : (11572422538733841586463559624554477906308872359223858505575644775390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2617574452425152615432114742229717221545622850158609017997875379720139180014986865386962890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (166357761229562735953225003573644928430515915951873636757845384609 : Int) * (5499810034535935116769 : Int) * (2617574452425152615432114742229717221545622850158609017997875379720139180014986865386962890625 : Int) = (914936084533282278818034555221920992147735143358168483859449661793315923483272130408321 : Int) * 11572422538733841586463559624554477906308872359223858505575644775390625 * 226190708441894300550625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F01LogP3 * (q11EdgeS005G015082F01LogY ^ 2)) = N3.frac (914936084533282278818034555221920992147735143358168483859449661793315923483272130408321) (2617574452425152615432114742229717221545622850158609017997875379720139180014986865386962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2617574452425152615432114742229717221545622850158609017997875379720139180014986865386962890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2617574452425152615432114742229717221545622850158609017997875379720139180014986865386962890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (914936084533282278818034555221920992147735143358168483859449661793315923483272130408321 : Int) * 2617574452425152615432114742229717221545622850158609017997875379720139180014986865386962890625 = (914936084533282278818034555221920992147735143358168483859449661793315923483272130408321 : Int) * 2617574452425152615432114742229717221545622850158609017997875379720139180014986865386962890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F01LogP3 * (q11EdgeS005G015082F01LogY ^ 2)) = q11EdgeS005G015082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F01LogY ^ 2) 3 q11EdgeS005G015082F01LogP3 q11EdgeS005G015082F01LogP4 q11EdgeS005G015082F01LogP3_exact hBridge19
theorem q11EdgeS005G015082F01LogP5_exact : (q11EdgeS005G015082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082F01LogP5 := by
  have hBridge1 : q11EdgeS005G015082F01LogP5 = N3.frac (5031974658675164461298328399933429934025286157450872249547313276835975196382554621367954871321500910784234849) (592071019793448818886239809738320437390786797531439658624526177485109755929874559506276076585313650932407379150390625) := by simp only [q11EdgeS005G015082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F01LogP4 = N3.frac (914936084533282278818034555221920992147735143358168483859449661793315923483272130408321) (2617574452425152615432114742229717221545622850158609017997875379720139180014986865386962890625) := by simp only [q11EdgeS005G015082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge10 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge9.trans hBridge8
  have hInt11 : (2617574452425152615432114742229717221545622850158609017997875379720139180014986865386962890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (592071019793448818886239809738320437390786797531439658624526177485109755929874559506276076585313650932407379150390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (914936084533282278818034555221920992147735143358168483859449661793315923483272130408321 : Int) * (5499810034535935116769 : Int) * (592071019793448818886239809738320437390786797531439658624526177485109755929874559506276076585313650932407379150390625 : Int) = (5031974658675164461298328399933429934025286157450872249547313276835975196382554621367954871321500910784234849 : Int) * 2617574452425152615432114742229717221545622850158609017997875379720139180014986865386962890625 * 226190708441894300550625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F01LogP4 * (q11EdgeS005G015082F01LogY ^ 2)) = N3.frac (5031974658675164461298328399933429934025286157450872249547313276835975196382554621367954871321500910784234849) (592071019793448818886239809738320437390786797531439658624526177485109755929874559506276076585313650932407379150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (592071019793448818886239809738320437390786797531439658624526177485109755929874559506276076585313650932407379150390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (592071019793448818886239809738320437390786797531439658624526177485109755929874559506276076585313650932407379150390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5031974658675164461298328399933429934025286157450872249547313276835975196382554621367954871321500910784234849 : Int) * 592071019793448818886239809738320437390786797531439658624526177485109755929874559506276076585313650932407379150390625 = (5031974658675164461298328399933429934025286157450872249547313276835975196382554621367954871321500910784234849 : Int) * 592071019793448818886239809738320437390786797531439658624526177485109755929874559506276076585313650932407379150390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F01LogP4 * (q11EdgeS005G015082F01LogY ^ 2)) = q11EdgeS005G015082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F01LogY ^ 2) 4 q11EdgeS005G015082F01LogP4 q11EdgeS005G015082F01LogP5 q11EdgeS005G015082F01LogP4_exact hBridge19
theorem q11EdgeS005G015082F01LogP6_exact : (q11EdgeS005G015082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082F01LogP6 := by
  have hBridge1 : q11EdgeS005G015082F01LogP6 = N3.frac (27674904721312206577124474385787241495551058521988132763104538056125957205651206798885821124750525025547684591504163621163134082881) (133920963414995011273563669703825470719975826504347237826259118580763555213073587463454043126015708904022915963460129114465773105621337890625) := by simp only [q11EdgeS005G015082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F01LogP5 = N3.frac (5031974658675164461298328399933429934025286157450872249547313276835975196382554621367954871321500910784234849) (592071019793448818886239809738320437390786797531439658624526177485109755929874559506276076585313650932407379150390625) := by simp only [q11EdgeS005G015082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge10 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge9.trans hBridge8
  have hInt11 : (592071019793448818886239809738320437390786797531439658624526177485109755929874559506276076585313650932407379150390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (133920963414995011273563669703825470719975826504347237826259118580763555213073587463454043126015708904022915963460129114465773105621337890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5031974658675164461298328399933429934025286157450872249547313276835975196382554621367954871321500910784234849 : Int) * (5499810034535935116769 : Int) * (133920963414995011273563669703825470719975826504347237826259118580763555213073587463454043126015708904022915963460129114465773105621337890625 : Int) = (27674904721312206577124474385787241495551058521988132763104538056125957205651206798885821124750525025547684591504163621163134082881 : Int) * 592071019793448818886239809738320437390786797531439658624526177485109755929874559506276076585313650932407379150390625 * 226190708441894300550625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F01LogP5 * (q11EdgeS005G015082F01LogY ^ 2)) = N3.frac (27674904721312206577124474385787241495551058521988132763104538056125957205651206798885821124750525025547684591504163621163134082881) (133920963414995011273563669703825470719975826504347237826259118580763555213073587463454043126015708904022915963460129114465773105621337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133920963414995011273563669703825470719975826504347237826259118580763555213073587463454043126015708904022915963460129114465773105621337890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (133920963414995011273563669703825470719975826504347237826259118580763555213073587463454043126015708904022915963460129114465773105621337890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27674904721312206577124474385787241495551058521988132763104538056125957205651206798885821124750525025547684591504163621163134082881 : Int) * 133920963414995011273563669703825470719975826504347237826259118580763555213073587463454043126015708904022915963460129114465773105621337890625 = (27674904721312206577124474385787241495551058521988132763104538056125957205651206798885821124750525025547684591504163621163134082881 : Int) * 133920963414995011273563669703825470719975826504347237826259118580763555213073587463454043126015708904022915963460129114465773105621337890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F01LogP5 * (q11EdgeS005G015082F01LogY ^ 2)) = q11EdgeS005G015082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F01LogY ^ 2) 5 q11EdgeS005G015082F01LogP5 q11EdgeS005G015082F01LogP6 q11EdgeS005G015082F01LogP5_exact hBridge19
def q11EdgeS005G015082F01LogPositive : QI := ⟨((1940650649345 : Rat) / 1099511627776), ((1940650649493 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082F01LogPositive_exact : logPos q11EdgeS005G015082F01LogArgument q11EdgeS005G015082F01LogK = q11EdgeS005G015082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082F01LogArgument q11EdgeS005G015082F01LogK q11EdgeS005G015082F01LogDown q11EdgeS005G015082F01LogUp q11EdgeS005G015082F01LogY q11EdgeS005G015082F01LogH0 q11EdgeS005G015082F01LogP6 q11EdgeS005G015082F01LogPositive
    q11EdgeS005G015082F01LogDown_exact q11EdgeS005G015082F01LogUp_exact q11EdgeS005G015082F01LogY_exact q11EdgeS005G015082F01LogH0_exact q11EdgeS005G015082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F01LogDown = N3.frac (200717202831) (274877906944) := by simp only [q11EdgeS005G015082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082F01LogUp = N3.frac (802868811325) (1099511627776) := by simp only [q11EdgeS005G015082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082F01LogY = N3.frac (-74160704113) (475595109775) := by simp only [q11EdgeS005G015082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082F01LogH0 = N3.frac (413680104824446483118498532841030769373787666708981961557385652354379513692007230074191465855099793626068435931495343612) (410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125) := by simp only [q11EdgeS005G015082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082F01LogP6 = N3.frac (27674904721312206577124474385787241495551058521988132763104538056125957205651206798885821124750525025547684591504163621163134082881) (133920963414995011273563669703825470719975826504347237826259118580763555213073587463454043126015708904022915963460129114465773105621337890625) := by simp only [q11EdgeS005G015082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (200717202831 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (475595109775 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-74160704113 : Int) * 1 < (0 : Int) * 475595109775 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G015082F01LogY) = N3.frac (74160704113) (475595109775) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-74160704113) (475595109775))
  have hInt18 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-74160704113 : Int) * (413680104824446483118498532841030769373787666708981961557385652354379513692007230074191465855099793626068435931495343612 : Int) * (195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875 : Int) = (-30678807851320599443554419210848296153458209448893471730511618034084620934621780402588828336989798327190224640604323715246796676156 : Int) * 475595109775 * 410305216716860031488164188148656063111815250689287683426796640997181060859403069737849321073622360096158313751220703125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogH0) = N3.frac (-30678807851320599443554419210848296153458209448893471730511618034084620934621780402588828336989798327190224640604323715246796676156) (195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-30678807851320599443554419210848296153458209448893471730511618034084620934621780402588828336989798327190224640604323715246796676156 : Int) * (195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875 : Int) = (-61357615702641198887108838421696592306916418897786943461023236068169241869243560805177656673979596654380449281208647430493593352312 : Int) * 1 * 195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogH0)) = N3.frac (-61357615702641198887108838421696592306916418897786943461023236068169241869243560805177656673979596654380449281208647430493593352312) (195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (133920963414995011273563669703825470719975826504347237826259118580763555213073587463454043126015708904022915963460129114465773105621337890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63692155296528311267727876048242716484507951491681379088697737879012985244881006344834489441185025234583223656757419995030022900648222863674163818359375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (74160704113 : Int) * (27674904721312206577124474385787241495551058521988132763104538056125957205651206798885821124750525025547684591504163621163134082881 : Int) * (63692155296528311267727876048242716484507951491681379088697737879012985244881006344834489441185025234583223656757419995030022900648222863674163818359375 : Int) = (2052390420392701277061260659295015029122037656933109018341956770067905299387199438893545278503668547361043602762789551916617811624283459589553 : Int) * 475595109775 * 133920963414995011273563669703825470719975826504347237826259118580763555213073587463454043126015708904022915963460129114465773105621337890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G015082F01LogY) * q11EdgeS005G015082F01LogP6) = N3.frac (2052390420392701277061260659295015029122037656933109018341956770067905299387199438893545278503668547361043602762789551916617811624283459589553) (63692155296528311267727876048242716484507951491681379088697737879012985244881006344834489441185025234583223656757419995030022900648222863674163818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (475595109775 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-74160704113 : Int) * (-74160704113 : Int) * (226190708441894300550625 : Int) = (5499810034535935116769 : Int) * 475595109775 * 475595109775 := by decide +kernel
  have hBridge37 : (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) = N3.frac (5499810034535935116769) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G015082F01LogY ^ 2) = (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogY) := pow_two q11EdgeS005G015082F01LogY
  have hBridge39 : (q11EdgeS005G015082F01LogY ^ 2) = N3.frac (5499810034535935116769) (226190708441894300550625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 226190708441894300550625 - (5499810034535935116769 : Int) * 1) * (226190708441894300550625 : Int) = (220690898407358365433856 : Int) * 1 * 226190708441894300550625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G015082F01LogY ^ 2)) = N3.frac (220690898407358365433856) (226190708441894300550625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (63692155296528311267727876048242716484507951491681379088697737879012985244881006344834489441185025234583223656757419995030022900648222863674163818359375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (226190708441894300550625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (62143485339066048553006250696039712014967362414159132779777500472551696247928960975515217982418802895549555305546748360988612362240000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (220690898407358365433856 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2052390420392701277061260659295015029122037656933109018341956770067905299387199438893545278503668547361043602762789551916617811624283459589553 : Int) * 226190708441894300550625 * (62143485339066048553006250696039712014967362414159132779777500472551696247928960975515217982418802895549555305546748360988612362240000000000000000000000 : Int) = (2052390420392701277061260659295015029122037656933109018341956770067905299387199438893545278503668547361043602762789551916617811624283459589553 : Int) * 63692155296528311267727876048242716484507951491681379088697737879012985244881006344834489441185025234583223656757419995030022900648222863674163818359375 * (220690898407358365433856 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G015082F01LogY) * q11EdgeS005G015082F01LogP6) / ((1 : Rat) - (q11EdgeS005G015082F01LogY ^ 2))) = N3.frac (2052390420392701277061260659295015029122037656933109018341956770067905299387199438893545278503668547361043602762789551916617811624283459589553) (62143485339066048553006250696039712014967362414159132779777500472551696247928960975515217982418802895549555305546748360988612362240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (62143485339066048553006250696039712014967362414159132779777500472551696247928960975515217982418802895549555305546748360988612362240000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (31071742669533024276503125348019856007483681207079566389888750236275848123964480487757608991209401447774777652773374180494306181120000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2052390420392701277061260659295015029122037656933109018341956770067905299387199438893545278503668547361043602762789551916617811624283459589553 : Int) * (31071742669533024276503125348019856007483681207079566389888750236275848123964480487757608991209401447774777652773374180494306181120000000000000000000000 : Int) = (2052390420392701277061260659295015029122037656933109018341956770067905299387199438893545278503668547361043602762789551916617811624283459589553 : Int) * 1 * 62143485339066048553006250696039712014967362414159132779777500472551696247928960975515217982418802895549555305546748360988612362240000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G015082F01LogY) * q11EdgeS005G015082F01LogP6) / ((1 : Rat) - (q11EdgeS005G015082F01LogY ^ 2)))) = N3.frac (2052390420392701277061260659295015029122037656933109018341956770067905299387199438893545278503668547361043602762789551916617811624283459589553) (31071742669533024276503125348019856007483681207079566389888750236275848123964480487757608991209401447774777652773374180494306181120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G015082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G015082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G015082F01LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G015082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((802868811325 : Int) * 274877906944 - (200717202831 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G015082F01LogUp - q11EdgeS005G015082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (802868811324 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (200717202831 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (802868811324 : Int) = (1 : Int) * 1099511627776 * (200717202831 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082F01LogUp - q11EdgeS005G015082F01LogDown) / q11EdgeS005G015082F01LogDown) = N3.frac (1) (802868811324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (31071742669533024276503125348019856007483681207079566389888750236275848123964480487757608991209401447774777652773374180494306181120000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1435514511332425721574444391078517347545746071767075967212860260915944183327158998534401535393874346887194727558129887138836945567744000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-61357615702641198887108838421696592306916418897786943461023236068169241869243560805177656673979596654380449281208647430493593352312 : Int) * 31071742669533024276503125348019856007483681207079566389888750236275848123964480487757608991209401447774777652773374180494306181120000000000000000000000 - (2052390420392701277061260659295015029122037656933109018341956770067905299387199438893545278503668547361043602762789551916617811624283459589553 : Int) * 195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875) * (1435514511332425721574444391078517347545746071767075967212860260915944183327158998534401535393874346887194727558129887138836945567744000000000000000000000 : Int) = (-451368911213131277213451627453520229813772116612018743445495210337344336712694159283305128000683074975797518086325971782390468787345940455472353411059851 : Int) * 195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875 * 31071742669533024276503125348019856007483681207079566389888750236275848123964480487757608991209401447774777652773374180494306181120000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082F01LogY) * q11EdgeS005G015082F01LogP6) / ((1 : Rat) - (q11EdgeS005G015082F01LogY ^ 2))))) = N3.frac (-451368911213131277213451627453520229813772116612018743445495210337344336712694159283305128000683074975797518086325971782390468787345940455472353411059851) (1435514511332425721574444391078517347545746071767075967212860260915944183327158998534401535393874346887194727558129887138836945567744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G015082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1435514511332425721574444391078517347545746071767075967212860260915944183327158998534401535393874346887194727558129887138836945567744000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1435514511332425721574444391078517347545746071767075967212860260915944183327158998534401535393874346887194727558129887138836945567744000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-451368911213131277213451627453520229813772116612018743445495210337344336712694159283305128000683074975797518086325971782390468787345940455472353411059851 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1435514511332425721574444391078517347545746071767075967212860260915944183327158998534401535393874346887194727558129887138836945567744000000000000000000000) * (1435514511332425721574444391078517347545746071767075967212860260915944183327158998534401535393874346887194727558129887138836945567744000000000000000000000 : Int) = (2533699597335744368854808262611669415170430966851574956265787359669557204119660825139410797658823455246933436869539207802622992636433844200612449032875893 : Int) * 1435514511332425721574444391078517347545746071767075967212860260915944183327158998534401535393874346887194727558129887138836945567744000000000000000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082F01LogY) * q11EdgeS005G015082F01LogP6) / ((1 : Rat) - (q11EdgeS005G015082F01LogY ^ 2))))) + ((q11EdgeS005G015082F01LogK : Rat) * L2.lo)) = N3.frac (2533699597335744368854808262611669415170430966851574956265787359669557204119660825139410797658823455246933436869539207802622992636433844200612449032875893) (1435514511332425721574444391078517347545746071767075967212860260915944183327158998534401535393874346887194727558129887138836945567744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (31071742669533024276503125348019856007483681207079566389888750236275848123964480487757608991209401447774777652773374180494306181120000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-61357615702641198887108838421696592306916418897786943461023236068169241869243560805177656673979596654380449281208647430493593352312 : Int) * 31071742669533024276503125348019856007483681207079566389888750236275848123964480487757608991209401447774777652773374180494306181120000000000000000000000 + (2052390420392701277061260659295015029122037656933109018341956770067905299387199438893545278503668547361043602762789551916617811624283459589553 : Int) * 195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875) * (7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 : Int) = (-2256844555117452011845830147265298724474563639605712319724379685212737655792098548099639499234597456210292721550827714435543570951252273306942808724925769 : Int) * 195139154585710211768923403675783834354383102251090920215922796651655592104978758792944428328418647206826992784290702342987060546875 * 31071742669533024276503125348019856007483681207079566389888750236275848123964480487757608991209401447774777652773374180494306181120000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F01LogY) * q11EdgeS005G015082F01LogP6) / ((1 : Rat) - (q11EdgeS005G015082F01LogY ^ 2))))) = N3.frac (-2256844555117452011845830147265298724474563639605712319724379685212737655792098548099639499234597456210292721550827714435543570951252273306942808724925769) (7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (802868811324 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2256844555117452011845830147265298724474563639605712319724379685212737655792098548099639499234597456210292721550827714435543570951252273306942808724925769 : Int) * 802868811324 + (1 : Int) * 7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000) * (7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 : Int) = (-2256844555108512104783273200188170614310120996878058381607862784064471696644581544661277903844833522821322331821228955161532301093972273306942808724925769 : Int) * 7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 * 802868811324 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F01LogY) * q11EdgeS005G015082F01LogP6) / ((1 : Rat) - (q11EdgeS005G015082F01LogY ^ 2))))) + ((q11EdgeS005G015082F01LogUp - q11EdgeS005G015082F01LogDown) / q11EdgeS005G015082F01LogDown)) = N3.frac (-2256844555108512104783273200188170614310120996878058381607862784064471696644581544661277903844833522821322331821228955161532301093972273306942808724925769) (7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G015082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2256844555108512104783273200188170614310120996878058381607862784064471696644581544661277903844833522821322331821228955161532301093972273306942808724925769 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000) * (7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 : Int) = (12668497987635866125579558967807763996434511086306087877161736257046542147025386281366040887202606513270348465989005057966842926938298598280563757678269111 : Int) * 7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F01LogY) * q11EdgeS005G015082F01LogP6) / ((1 : Rat) - (q11EdgeS005G015082F01LogY ^ 2))))) + ((q11EdgeS005G015082F01LogUp - q11EdgeS005G015082F01LogDown) / q11EdgeS005G015082F01LogDown)) + ((q11EdgeS005G015082F01LogK : Rat) * L2.hi)) = N3.frac (12668497987635866125579558967807763996434511086306087877161736257046542147025386281366040887202606513270348465989005057966842926938298598280563757678269111) (7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1435514511332425721574444391078517347545746071767075967212860260915944183327158998534401535393874346887194727558129887138836945567744000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1940650649345 : Int) * 1435514511332425721574444391078517347545746071767075967212860260915944183327158998534401535393874346887194727558129887138836945567744000000000000000000000 ≤ (2533699597335744368854808262611669415170430966851574956265787359669557204119660825139410797658823455246933436869539207802622992636433844200612449032875893 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2533699597335744368854808262611669415170430966851574956265787359669557204119660825139410797658823455246933436869539207802622992636433844200612449032875893 : Int) * 1099511627776 < ((1940650649345 : Int)+1) * 1435514511332425721574444391078517347545746071767075967212860260915944183327158998534401535393874346887194727558129887138836945567744000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082F01LogY) * q11EdgeS005G015082F01LogP6) / ((1 : Rat) - (q11EdgeS005G015082F01LogY ^ 2))))) + ((q11EdgeS005G015082F01LogK : Rat) * L2.lo))) = N3.frac (1940650649345) 1099511627776 := root129_rdn_cert (1940650649345 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1940650649493 : Int)-1) * 7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 < (12668497987635866125579558967807763996434511086306087877161736257046542147025386281366040887202606513270348465989005057966842926938298598280563757678269111 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (12668497987635866125579558967807763996434511086306087877161736257046542147025386281366040887202606513270348465989005057966842926938298598280563757678269111 : Int) * 1099511627776 ≤ (1940650649493 : Int) * 7177572556662128607872221955392586737728730358835379836064301304579720916635794992672007676969371734435973637790649435694184727838720000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F01LogY) * q11EdgeS005G015082F01LogP6) / ((1 : Rat) - (q11EdgeS005G015082F01LogY ^ 2))))) + ((q11EdgeS005G015082F01LogUp - q11EdgeS005G015082F01LogDown) / q11EdgeS005G015082F01LogDown)) + ((q11EdgeS005G015082F01LogK : Rat) * L2.hi))) = N3.frac (1940650649493) 1099511627776 := root129_rup_cert (1940650649493 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G015082F01LogPositive.lo = N3.frac (1940650649345) (1099511627776) := by simp only [q11EdgeS005G015082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G015082F01LogPositive.hi = N3.frac (1940650649493) (1099511627776) := by simp only [q11EdgeS005G015082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1940650649345 : Int) * 1099511627776 = (1940650649345 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082F01LogY) * q11EdgeS005G015082F01LogP6) / ((1 : Rat) - (q11EdgeS005G015082F01LogY ^ 2))))) + ((q11EdgeS005G015082F01LogK : Rat) * L2.lo))) = q11EdgeS005G015082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1940650649493 : Int) * 1099511627776 = (1940650649493 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G015082F01LogY * q11EdgeS005G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F01LogY) * q11EdgeS005G015082F01LogP6) / ((1 : Rat) - (q11EdgeS005G015082F01LogY ^ 2))))) + ((q11EdgeS005G015082F01LogUp - q11EdgeS005G015082F01LogDown) / q11EdgeS005G015082F01LogDown)) + ((q11EdgeS005G015082F01LogK : Rat) * L2.hi))) = q11EdgeS005G015082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G015082F01LogValue : QI := ⟨((1940650649345 : Rat) / 1099511627776), ((1940650649493 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082F01LogValue_exact : logI q11EdgeS005G015082F01LogArgument = q11EdgeS005G015082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082F01LogArgument q11EdgeS005G015082F01LogK q11EdgeS005G015082F01LogPositive q11EdgeS005G015082F01LogValue q11EdgeS005G015082F01LogK_exact q11EdgeS005G015082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F01LogArgument = N3.frac (891071134992710608894522356781810841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (152537852429968186100652546025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 152537852429968186100652546025000000 < (891071134992710608894522356781810841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082F01LogPositive.lo = N3.frac (1940650649345) (1099511627776) := by simp only [q11EdgeS005G015082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082F01LogPositive.hi = N3.frac (1940650649493) (1099511627776) := by simp only [q11EdgeS005G015082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082F01LogValue.lo = N3.frac (1940650649345) (1099511627776) := by simp only [q11EdgeS005G015082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082F01LogValue.hi = N3.frac (1940650649493) (1099511627776) := by simp only [q11EdgeS005G015082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1940650649345 : Int) * 1099511627776 = (1940650649345 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082F01LogPositive.lo = q11EdgeS005G015082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1940650649493 : Int) * 1099511627776 = (1940650649493 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082F01LogPositive.hi = q11EdgeS005G015082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082F01AtanMagnitude : Rat := ((44566008669470791 : Rat) / 21959325250000000)
def q11EdgeS005G015082F01AtanReduced : Rat := ((21959325250000000 : Rat) / 44566008669470791)
def q11EdgeS005G015082F01AtanRatio : Rat := ((-647358169470791 : Rat) / 111091342588941582)
def q11EdgeS005G015082F01AtanDown : Rat := ((-3203570225 : Rat) / 549755813888)
def q11EdgeS005G015082F01AtanUp : Rat := ((-6407140449 : Rat) / 1099511627776)
def q11EdgeS005G015082F01AtanIndex : Nat := 2
theorem q11EdgeS005G015082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082F01AtanArgument = q11EdgeS005G015082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082F01AtanArgument = N3.frac (44566008669470791) (21959325250000000) := by simp only [q11EdgeS005G015082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (21959325250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 21959325250000000 ≤ (44566008669470791 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G015082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082F01AtanMagnitude = N3.frac (44566008669470791) (21959325250000000) := by simp only [q11EdgeS005G015082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (21959325250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (21959325250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (44566008669470791 : Int) * 21959325250000000 = (44566008669470791 : Int) * 21959325250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082F01AtanArgument = q11EdgeS005G015082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082F01AtanMagnitude = q11EdgeS005G015082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G015082F01AtanMagnitude = N3.frac (44566008669470791) (21959325250000000) := by simp only [q11EdgeS005G015082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (21959325250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 21959325250000000 < (44566008669470791 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G015082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (21959325250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (44566008669470791 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (44566008669470791 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 21959325250000000 * (44566008669470791 : Int) = (21959325250000000 : Int) * 1 * (44566008669470791 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G015082F01AtanMagnitude) = N3.frac (21959325250000000) (44566008669470791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G015082F01AtanReduced = N3.frac (21959325250000000) (44566008669470791) := by simp only [q11EdgeS005G015082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (44566008669470791 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (44566008669470791 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (21959325250000000 : Int) * 44566008669470791 = (21959325250000000 : Int) * 44566008669470791 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G015082F01AtanMagnitude) = q11EdgeS005G015082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G015082F01AtanIndex_exact : atIdx q11EdgeS005G015082F01AtanReduced = q11EdgeS005G015082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G015082F01AtanReduced = N3.frac (21959325250000000) (44566008669470791) := by simp only [q11EdgeS005G015082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (44566008669470791 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 44566008669470791 ≤ (21959325250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (44566008669470791 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 44566008669470791 ≤ (21959325250000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (44566008669470791 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (21959325250000000 : Int) * 8 < (5 : Int) * 44566008669470791 := by decide +kernel
  have hBridge37 : q11EdgeS005G015082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G015082F01AtanIndex]
theorem q11EdgeS005G015082F01AtanRatio_exact : (q11EdgeS005G015082F01AtanReduced - (q11EdgeS005G015082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082F01AtanReduced * ((q11EdgeS005G015082F01AtanIndex : Rat) / 4)) = q11EdgeS005G015082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G015082F01AtanReduced = N3.frac (21959325250000000) (44566008669470791) := by simp only [q11EdgeS005G015082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G015082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G015082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G015082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (44566008669470791 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (89132017338941582 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((21959325250000000 : Int) * 2 - (1 : Int) * 44566008669470791) * (89132017338941582 : Int) = (-647358169470791 : Int) * 44566008669470791 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082F01AtanReduced - ((q11EdgeS005G015082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-647358169470791) (89132017338941582) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (44566008669470791 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (44566008669470791 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21959325250000000 : Int) * (1 : Int) * (44566008669470791 : Int) = (10979662625000000 : Int) * 44566008669470791 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F01AtanReduced * ((q11EdgeS005G015082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (10979662625000000) (44566008669470791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (44566008669470791 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44566008669470791 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 44566008669470791 + (10979662625000000 : Int) * 1) * (44566008669470791 : Int) = (55545671294470791 : Int) * 1 * 44566008669470791 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082F01AtanReduced * ((q11EdgeS005G015082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (55545671294470791) (44566008669470791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (89132017338941582 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (44566008669470791 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (111091342588941582 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55545671294470791 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-647358169470791 : Int) * 44566008669470791 * (111091342588941582 : Int) = (-647358169470791 : Int) * 89132017338941582 * (55545671294470791 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082F01AtanReduced - ((q11EdgeS005G015082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082F01AtanReduced * ((q11EdgeS005G015082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-647358169470791) (111091342588941582) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082F01AtanRatio = N3.frac (-647358169470791) (111091342588941582) := by simp only [q11EdgeS005G015082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (111091342588941582 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (111091342588941582 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-647358169470791 : Int) * 111091342588941582 = (-647358169470791 : Int) * 111091342588941582 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082F01AtanReduced - ((q11EdgeS005G015082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082F01AtanReduced * ((q11EdgeS005G015082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082F01AtanDown_exact : rdn q11EdgeS005G015082F01AtanRatio = q11EdgeS005G015082F01AtanDown := by
  have hBridge1 : q11EdgeS005G015082F01AtanRatio = N3.frac (-647358169470791) (111091342588941582) := by simp only [q11EdgeS005G015082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (111091342588941582 : Nat) := by decide +kernel
  have hInt3 : (-6407140450 : Int) * 111091342588941582 ≤ (-647358169470791 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-647358169470791 : Int) * 1099511627776 < ((-6407140450 : Int)+1) * 111091342588941582 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082F01AtanRatio) = N3.frac (-6407140450) 1099511627776 := root129_rdn_cert (-6407140450 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-6407140450 : Int) * 549755813888 = (-3203570225 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082F01AtanRatio) = q11EdgeS005G015082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082F01AtanUp_exact : rup q11EdgeS005G015082F01AtanRatio = q11EdgeS005G015082F01AtanUp := by
  have hBridge1 : q11EdgeS005G015082F01AtanRatio = N3.frac (-647358169470791) (111091342588941582) := by simp only [q11EdgeS005G015082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (111091342588941582 : Nat) := by decide +kernel
  have hInt3 : ((-6407140449 : Int)-1) * 111091342588941582 < (-647358169470791 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-647358169470791 : Int) * 1099511627776 ≤ (-6407140449 : Int) * 111091342588941582 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082F01AtanRatio) = N3.frac (-6407140449) 1099511627776 := root129_rup_cert (-6407140449 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082F01AtanUp = N3.frac (-6407140449) (1099511627776) := by simp only [q11EdgeS005G015082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-6407140449 : Int) * 1099511627776 = (-6407140449 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082F01AtanRatio) = q11EdgeS005G015082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082F01AtanH0 : Rat := ((1747537998640825683007555727503639867211321163768498522707053178853541437682140609446852745440661329068672594672679133857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS005G015082F01AtanH1 : Rat := ((1927355283817967115849564259259286071633789138394654375061505663140348555058615845034860650959551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS005G015082F01AtanH2 : Rat := ((19131176848121581923543971511071452016201400699014489555560335509722401637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G015082F01AtanH3 : Rat := ((9042802552118223265189693060118445485234269639039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G015082F01AtanH4 : Rat := ((3324453638180551671486359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G015082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082F01AtanP1 : Rat := ((10262862186506550625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G015082F01AtanP2 : Rat := ((105326340259226017105470926035687890625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G015082F01AtanP3 : Rat := ((1080949714689533252066400341515101127696122879551025390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G015082F01AtanP4 : Rat := ((11093637952402255296191421175865334945893184722526326993684563037261962890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G015082F01AtanP5 : Rat := ((113852477452503062978714248875083326360704341816604877597392525324654394385707511997222900390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G015082F01AtanP6 : Rat := ((1168452285687383339704786822045767772170448591850746504984853116478450639733340335117516872701578199863433837890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G015082F01AtanH6_exact : hsum (-q11EdgeS005G015082F01AtanDown ^ 2) 6 0 = q11EdgeS005G015082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge8 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (-10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082F01AtanH5_exact : hsum (-q11EdgeS005G015082F01AtanDown ^ 2) 5 1 = q11EdgeS005G015082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge8 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (-10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10262862186506550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH6)) = q11EdgeS005G015082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F01AtanDown ^ 2) 5 0 q11EdgeS005G015082F01AtanH6 q11EdgeS005G015082F01AtanH5 q11EdgeS005G015082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cd3d38dc69109a8b : q11EdgeS005G015082F01AtanH4 = N3.frac (3324453638180551671486359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanH4_exact : hsum (-q11EdgeS005G015082F01AtanDown ^ 2) 4 2 = q11EdgeS005G015082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge8 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (-10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F01AtanH4 = N3.frac (3324453638180551671486359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd3d38dc69109a8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10262862186506550625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-10262862186506550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH5) = N3.frac (-10262862186506550625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-10262862186506550625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324453638180551671486359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH5)) = N3.frac (3324453638180551671486359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324453638180551671486359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324453638180551671486359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH5)) = q11EdgeS005G015082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F01AtanDown ^ 2) 4 1 q11EdgeS005G015082F01AtanH5 q11EdgeS005G015082F01AtanH4 q11EdgeS005G015082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5ee0fe575968d52d : q11EdgeS005G015082F01AtanH3 = N3.frac (9042802552118223265189693060118445485234269639039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanH3_exact : hsum (-q11EdgeS005G015082F01AtanDown ^ 2) 3 3 = q11EdgeS005G015082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge8 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (-10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F01AtanH3 = N3.frac (9042802552118223265189693060118445485234269639039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5ee0fe575968d52d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F01AtanH4 = N3.frac (3324453638180551671486359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd3d38dc69109a8b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10262862186506550625 : Int) * (3324453638180551671486359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-34118409534077313658120330507956983830424375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH4) = N3.frac (-34118409534077313658120330507956983830424375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-34118409534077313658120330507956983830424375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042802552118223265189693060118445485234269639039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH4)) = N3.frac (9042802552118223265189693060118445485234269639039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042802552118223265189693060118445485234269639039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042802552118223265189693060118445485234269639039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH4)) = q11EdgeS005G015082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F01AtanDown ^ 2) 3 2 q11EdgeS005G015082F01AtanH4 q11EdgeS005G015082F01AtanH3 q11EdgeS005G015082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c688492567c5f37b : q11EdgeS005G015082F01AtanH2 = N3.frac (19131176848121581923543971511071452016201400699014489555560335509722401637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanH2_exact : hsum (-q11EdgeS005G015082F01AtanDown ^ 2) 2 4 = q11EdgeS005G015082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge8 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (-10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F01AtanH2 = N3.frac (19131176848121581923543971511071452016201400699014489555560335509722401637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c688492567c5f37b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F01AtanH3 = N3.frac (9042802552118223265189693060118445485234269639039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5ee0fe575968d52d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10262862186506550625 : Int) * (9042802552118223265189693060118445485234269639039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-92805036372179045034347832092507598614674368364395070036327729849375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH3) = N3.frac (-92805036372179045034347832092507598614674368364395070036327729849375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-92805036372179045034347832092507598614674368364395070036327729849375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131176848121581923543971511071452016201400699014489555560335509722401637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH3)) = N3.frac (19131176848121581923543971511071452016201400699014489555560335509722401637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131176848121581923543971511071452016201400699014489555560335509722401637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131176848121581923543971511071452016201400699014489555560335509722401637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH3)) = q11EdgeS005G015082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F01AtanDown ^ 2) 2 3 q11EdgeS005G015082F01AtanH3 q11EdgeS005G015082F01AtanH2 q11EdgeS005G015082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_36f3b689e0e7c26f : q11EdgeS005G015082F01AtanH1 = N3.frac (1927355283817967115849564259259286071633789138394654375061505663140348555058615845034860650959551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanH1_exact : hsum (-q11EdgeS005G015082F01AtanDown ^ 2) 1 5 = q11EdgeS005G015082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge8 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (-10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F01AtanH1 = N3.frac (1927355283817967115849564259259286071633789138394654375061505663140348555058615845034860650959551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_36f3b689e0e7c26f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F01AtanH2 = N3.frac (19131176848121581923543971511071452016201400699014489555560335509722401637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c688492567c5f37b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10262862186506550625 : Int) * (19131176848121581923543971511071452016201400699014489555560335509722401637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-39268126291591311568608417145719277245020450606522820395162667982525626259026274921544674625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH2) = N3.frac (-39268126291591311568608417145719277245020450606522820395162667982525626259026274921544674625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-39268126291591311568608417145719277245020450606522820395162667982525626259026274921544674625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927355283817967115849564259259286071633789138394654375061505663140348555058615845034860650959551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH2)) = N3.frac (1927355283817967115849564259259286071633789138394654375061505663140348555058615845034860650959551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927355283817967115849564259259286071633789138394654375061505663140348555058615845034860650959551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927355283817967115849564259259286071633789138394654375061505663140348555058615845034860650959551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH2)) = q11EdgeS005G015082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F01AtanDown ^ 2) 1 4 q11EdgeS005G015082F01AtanH2 q11EdgeS005G015082F01AtanH1 q11EdgeS005G015082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8274727832a8ebab : q11EdgeS005G015082F01AtanH0 = N3.frac (1747537998640825683007555727503639867211321163768498522707053178853541437682140609446852745440661329068672594672679133857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanH0_exact : hsum (-q11EdgeS005G015082F01AtanDown ^ 2) 0 6 = q11EdgeS005G015082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge8 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (-10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F01AtanH0 = N3.frac (1747537998640825683007555727503639867211321163768498522707053178853541437682140609446852745440661329068672594672679133857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8274727832a8ebab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F01AtanH1 = N3.frac (1927355283817967115849564259259286071633789138394654375061505663140348555058615845034860650959551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_36f3b689e0e7c26f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10262862186506550625 : Int) * (1927355283817967115849564259259286071633789138394654375061505663140348555058615845034860650959551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-19780181662259015444259017929692271575432355184967909789530211564814327303675590592791495994449432382969953408769375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH1) = N3.frac (-19780181662259015444259017929692271575432355184967909789530211564814327303675590592791495994449432382969953408769375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-19780181662259015444259017929692271575432355184967909789530211564814327303675590592791495994449432382969953408769375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747537998640825683007555727503639867211321163768498522707053178853541437682140609446852745440661329068672594672679133857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH1)) = N3.frac (1747537998640825683007555727503639867211321163768498522707053178853541437682140609446852745440661329068672594672679133857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747537998640825683007555727503639867211321163768498522707053178853541437682140609446852745440661329068672594672679133857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747537998640825683007555727503639867211321163768498522707053178853541437682140609446852745440661329068672594672679133857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082F01AtanDown ^ 2)) * q11EdgeS005G015082F01AtanH1)) = q11EdgeS005G015082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F01AtanDown ^ 2) 0 5 q11EdgeS005G015082F01AtanH1 q11EdgeS005G015082F01AtanH0 q11EdgeS005G015082F01AtanH1_exact hBridge33
theorem q11EdgeS005G015082F01AtanP0_exact : (q11EdgeS005G015082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G015082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_85c95863409b6363 : q11EdgeS005G015082F01AtanP1 = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanP1_exact : (q11EdgeS005G015082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G015082F01AtanP1 = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_85c95863409b6363
  have hBridge2 : q11EdgeS005G015082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge10 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10262862186506550625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F01AtanP0 * (q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10262862186506550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (10262862186506550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F01AtanP0 * (q11EdgeS005G015082F01AtanDown ^ 2)) = q11EdgeS005G015082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F01AtanDown ^ 2) 0 q11EdgeS005G015082F01AtanP0 q11EdgeS005G015082F01AtanP1 q11EdgeS005G015082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_987c7dd019af74cf : q11EdgeS005G015082F01AtanP2 = N3.frac (105326340259226017105470926035687890625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanP2_exact : (q11EdgeS005G015082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G015082F01AtanP2 = N3.frac (105326340259226017105470926035687890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_987c7dd019af74cf
  have hBridge2 : q11EdgeS005G015082F01AtanP1 = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_85c95863409b6363
  have hBridge3 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge10 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10262862186506550625 : Int) * (10262862186506550625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (105326340259226017105470926035687890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F01AtanP1 * (q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (105326340259226017105470926035687890625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105326340259226017105470926035687890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (105326340259226017105470926035687890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F01AtanP1 * (q11EdgeS005G015082F01AtanDown ^ 2)) = q11EdgeS005G015082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F01AtanDown ^ 2) 1 q11EdgeS005G015082F01AtanP1 q11EdgeS005G015082F01AtanP2 q11EdgeS005G015082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_65c51b0314bcb230 : q11EdgeS005G015082F01AtanP3 = N3.frac (1080949714689533252066400341515101127696122879551025390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanP3_exact : (q11EdgeS005G015082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G015082F01AtanP3 = N3.frac (1080949714689533252066400341515101127696122879551025390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_65c51b0314bcb230
  have hBridge2 : q11EdgeS005G015082F01AtanP2 = N3.frac (105326340259226017105470926035687890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_987c7dd019af74cf
  have hBridge3 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge10 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105326340259226017105470926035687890625 : Int) * (10262862186506550625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1080949714689533252066400341515101127696122879551025390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F01AtanP2 * (q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (1080949714689533252066400341515101127696122879551025390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1080949714689533252066400341515101127696122879551025390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1080949714689533252066400341515101127696122879551025390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F01AtanP2 * (q11EdgeS005G015082F01AtanDown ^ 2)) = q11EdgeS005G015082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F01AtanDown ^ 2) 2 q11EdgeS005G015082F01AtanP2 q11EdgeS005G015082F01AtanP3 q11EdgeS005G015082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cfeef2b5f38f71de : q11EdgeS005G015082F01AtanP4 = N3.frac (11093637952402255296191421175865334945893184722526326993684563037261962890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanP4_exact : (q11EdgeS005G015082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G015082F01AtanP4 = N3.frac (11093637952402255296191421175865334945893184722526326993684563037261962890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cfeef2b5f38f71de
  have hBridge2 : q11EdgeS005G015082F01AtanP3 = N3.frac (1080949714689533252066400341515101127696122879551025390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_65c51b0314bcb230
  have hBridge3 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge10 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1080949714689533252066400341515101127696122879551025390625 : Int) * (10262862186506550625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11093637952402255296191421175865334945893184722526326993684563037261962890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F01AtanP3 * (q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (11093637952402255296191421175865334945893184722526326993684563037261962890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11093637952402255296191421175865334945893184722526326993684563037261962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11093637952402255296191421175865334945893184722526326993684563037261962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F01AtanP3 * (q11EdgeS005G015082F01AtanDown ^ 2)) = q11EdgeS005G015082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F01AtanDown ^ 2) 3 q11EdgeS005G015082F01AtanP3 q11EdgeS005G015082F01AtanP4 q11EdgeS005G015082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_baf2e98310fad1f4 : q11EdgeS005G015082F01AtanP5 = N3.frac (113852477452503062978714248875083326360704341816604877597392525324654394385707511997222900390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanP5_exact : (q11EdgeS005G015082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G015082F01AtanP5 = N3.frac (113852477452503062978714248875083326360704341816604877597392525324654394385707511997222900390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_baf2e98310fad1f4
  have hBridge2 : q11EdgeS005G015082F01AtanP4 = N3.frac (11093637952402255296191421175865334945893184722526326993684563037261962890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cfeef2b5f38f71de
  have hBridge3 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge10 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11093637952402255296191421175865334945893184722526326993684563037261962890625 : Int) * (10262862186506550625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (113852477452503062978714248875083326360704341816604877597392525324654394385707511997222900390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F01AtanP4 * (q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (113852477452503062978714248875083326360704341816604877597392525324654394385707511997222900390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113852477452503062978714248875083326360704341816604877597392525324654394385707511997222900390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (113852477452503062978714248875083326360704341816604877597392525324654394385707511997222900390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F01AtanP4 * (q11EdgeS005G015082F01AtanDown ^ 2)) = q11EdgeS005G015082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F01AtanDown ^ 2) 4 q11EdgeS005G015082F01AtanP4 q11EdgeS005G015082F01AtanP5 q11EdgeS005G015082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eed3727b87f6402e : q11EdgeS005G015082F01AtanP6 = N3.frac (1168452285687383339704786822045767772170448591850746504984853116478450639733340335117516872701578199863433837890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanP6_exact : (q11EdgeS005G015082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G015082F01AtanP6 = N3.frac (1168452285687383339704786822045767772170448591850746504984853116478450639733340335117516872701578199863433837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_eed3727b87f6402e
  have hBridge2 : q11EdgeS005G015082F01AtanP5 = N3.frac (113852477452503062978714248875083326360704341816604877597392525324654394385707511997222900390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_baf2e98310fad1f4
  have hBridge3 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3203570225 : Int) * (-3203570225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (10262862186506550625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F01AtanDown ^ 2) = (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanDown) := pow_two q11EdgeS005G015082F01AtanDown
  have hBridge10 : (q11EdgeS005G015082F01AtanDown ^ 2) = N3.frac (10262862186506550625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113852477452503062978714248875083326360704341816604877597392525324654394385707511997222900390625 : Int) * (10262862186506550625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1168452285687383339704786822045767772170448591850746504984853116478450639733340335117516872701578199863433837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F01AtanP5 * (q11EdgeS005G015082F01AtanDown ^ 2)) = N3.frac (1168452285687383339704786822045767772170448591850746504984853116478450639733340335117516872701578199863433837890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1168452285687383339704786822045767772170448591850746504984853116478450639733340335117516872701578199863433837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1168452285687383339704786822045767772170448591850746504984853116478450639733340335117516872701578199863433837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F01AtanP5 * (q11EdgeS005G015082F01AtanDown ^ 2)) = q11EdgeS005G015082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F01AtanDown ^ 2) 5 q11EdgeS005G015082F01AtanP5 q11EdgeS005G015082F01AtanP6 q11EdgeS005G015082F01AtanP5_exact hBridge19
def q11EdgeS005G015082F01AtanSeries : QI := ⟨((-21996009090716668085397591470614886455106278056306271482964957787370054385787965730205078121598111822055819677437559649252842643938828508193364285869591525 : Rat) / (9009 * 2 ^ 507)), ((-21996009087283583040256383700226979147729938323067998290894877415214489057481588861042012738591643406719334650240361095313195505148056199199526314394448923 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS005G015082F01AtanShifted : QI := ⟨((824042543617403539298638571661317298618742184778420167686636871085003820744177183957987390755862956460432115477631049078147843232316082524655801812667748948319889149818839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((164808508723808112363446655515035577252384014105887205535317696862267699266216400429604247165778887038665520624050894682016602721281430583834192557557615134929388434273493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G015082F01AtanPositive : QI := ⟨((400654698758137613465971523876209502262494716702997720194364488847512992974621042261035546479237894003489675323162315630733133984278435026690801875514038774823661363874603 : Rat) / (859165191650390625 * 2 ^ 507)), ((2003273493792325089857451951755643066639656848287830584241290576077425632491398875910976369147629674661276292316834682219418082158674526252981999412816827212389157663508521 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G015082F01AtanValue : QI := ⟨((305932489205 : Rat) / 274877906944), ((611864978411 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_76a8420868e90568 : q11EdgeS005G015082F01AtanSeries.lo = N3.frac (-21996009090716668085397591470614886455106278056306271482964957787370054385787965730205078121598111822055819677437559649252842643938828508193364285869591525) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_adcecb98237cd981 : q11EdgeS005G015082F01AtanSeries.hi = N3.frac (-21996009087283583040256383700226979147729938323067998290894877415214489057481588861042012738591643406719334650240361095313195505148056199199526314394448923) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanSeries_exact : atser q11EdgeS005G015082F01AtanRatio = q11EdgeS005G015082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082F01AtanRatio q11EdgeS005G015082F01AtanDown q11EdgeS005G015082F01AtanUp q11EdgeS005G015082F01AtanH0 q11EdgeS005G015082F01AtanP6 q11EdgeS005G015082F01AtanSeries
    q11EdgeS005G015082F01AtanDown_exact q11EdgeS005G015082F01AtanUp_exact q11EdgeS005G015082F01AtanH0_exact q11EdgeS005G015082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F01AtanDown = N3.frac (-3203570225) (549755813888) := by simp only [q11EdgeS005G015082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082F01AtanUp = N3.frac (-6407140449) (1099511627776) := by simp only [q11EdgeS005G015082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082F01AtanH0 = N3.frac (1747537998640825683007555727503639867211321163768498522707053178853541437682140609446852745440661329068672594672679133857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8274727832a8ebab
  have hBridge7 : q11EdgeS005G015082F01AtanP6 = N3.frac (1168452285687383339704786822045767772170448591850746504984853116478450639733340335117516872701578199863433837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_eed3727b87f6402e
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-3203570225 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-3203570225 : Int) * (1747537998640825683007555727503639867211321163768498522707053178853541437682140609446852745440661329068672594672679133857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-5598360699501839627498293978658874257721142263161110660300801961266804985562198670687291175253207138113326504566888494203074607825 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanH0) = N3.frac (-5598360699501839627498293978658874257721142263161110660300801961266804985562198670687291175253207138113326504566888494203074607825) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G015082F01AtanDown) = N3.frac (3203570225) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3203570225) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3203570225 : Int) * (1168452285687383339704786822045767772170448591850746504984853116478450639733340335117516872701578199863433837890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3743218951761294925239315353078195222189832733746229147392289519948821323581931037373998929321891231591595709323883056640625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G015082F01AtanDown) * q11EdgeS005G015082F01AtanP6) = N3.frac (3743218951761294925239315353078195222189832733746229147392289519948821323581931037373998929321891231591595709323883056640625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3743218951761294925239315353078195222189832733746229147392289519948821323581931037373998929321891231591595709323883056640625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3743218951761294925239315353078195222189832733746229147392289519948821323581931037373998929321891231591595709323883056640625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G015082F01AtanDown) * q11EdgeS005G015082F01AtanP6) / (13 : Rat)) = N3.frac (3743218951761294925239315353078195222189832733746229147392289519948821323581931037373998929321891231591595709323883056640625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-5598360699501839627498293978658874257721142263161110660300801961266804985562198670687291175253207138113326504566888494203074607825 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3743218951761294925239315353078195222189832733746229147392289519948821323581931037373998929321891231591595709323883056640625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-21996009090716668085397591470614886455106278056306271482964957787370054385787965730205078121598111822055819677437559649252842643938828508193364285869591525 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanH0) - (((-q11EdgeS005G015082F01AtanDown) * q11EdgeS005G015082F01AtanP6) / (13 : Rat))) = N3.frac (-21996009090716668085397591470614886455106278056306271482964957787370054385787965730205078121598111822055819677437559649252842643938828508193364285869591525) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-5598360699501839627498293978658874257721142263161110660300801961266804985562198670687291175253207138113326504566888494203074607825 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3743218951761294925239315353078195222189832733746229147392289519948821323581931037373998929321891231591595709323883056640625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-21996009090716668085397591465426784987965123289924580403598579209414946216815692131919364846949045467571263259637197133212701396952876855070462369365685275 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanH0) + (((-q11EdgeS005G015082F01AtanDown) * q11EdgeS005G015082F01AtanP6) / (13 : Rat))) = N3.frac (-21996009090716668085397591465426784987965123289924580403598579209414946216815692131919364846949045467571263259637197133212701396952876855070462369365685275) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-6407140449 : Int) * 549755813888 - (-3203570225 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G015082F01AtanUp - q11EdgeS005G015082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-21996009090716668085397591465426784987965123289924580403598579209414946216815692131919364846949045467571263259637197133212701396952876855070462369365685275 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-21996009087283583040256383700226979147729938323067998290894877415214489057481588861042012738591643406719334650240361095313195505148056199199526314394448923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanH0) + (((-q11EdgeS005G015082F01AtanDown) * q11EdgeS005G015082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G015082F01AtanUp - q11EdgeS005G015082F01AtanDown)) = N3.frac (-21996009087283583040256383700226979147729938323067998290894877415214489057481588861042012738591643406719334650240361095313195505148056199199526314394448923) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G015082F01AtanSeries.lo = N3.frac (-21996009090716668085397591470614886455106278056306271482964957787370054385787965730205078121598111822055819677437559649252842643938828508193364285869591525) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76a8420868e90568
  have hBridge53 : q11EdgeS005G015082F01AtanSeries.hi = N3.frac (-21996009087283583040256383700226979147729938323067998290894877415214489057481588861042012738591643406719334650240361095313195505148056199199526314394448923) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_adcecb98237cd981
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-21996009090716668085397591470614886455106278056306271482964957787370054385787965730205078121598111822055819677437559649252842643938828508193364285869591525 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-21996009090716668085397591470614886455106278056306271482964957787370054385787965730205078121598111822055819677437559649252842643938828508193364285869591525 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanH0) - (((-q11EdgeS005G015082F01AtanDown) * q11EdgeS005G015082F01AtanP6) / (13 : Rat))) = q11EdgeS005G015082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-21996009087283583040256383700226979147729938323067998290894877415214489057481588861042012738591643406719334650240361095313195505148056199199526314394448923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-21996009087283583040256383700226979147729938323067998290894877415214489057481588861042012738591643406719334650240361095313195505148056199199526314394448923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G015082F01AtanDown * q11EdgeS005G015082F01AtanH0) + (((-q11EdgeS005G015082F01AtanDown) * q11EdgeS005G015082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G015082F01AtanUp - q11EdgeS005G015082F01AtanDown)) = q11EdgeS005G015082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8cf9eb31ca98fff2 : q11EdgeS005G015082F01AtanShifted.lo = N3.frac (824042543617403539298638571661317298618742184778420167686636871085003820744177183957987390755862956460432115477631049078147843232316082524655801812667748948319889149818839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98df6ca249e0393e : q11EdgeS005G015082F01AtanShifted.hi = N3.frac (164808508723808112363446655515035577252384014105887205535317696862267699266216400429604247165778887038665520624050894682016602721281430583834192557557615134929388434273493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanShifted_exact : atanS q11EdgeS005G015082F01AtanReduced = q11EdgeS005G015082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082F01AtanReduced q11EdgeS005G015082F01AtanRatio q11EdgeS005G015082F01AtanIndex q11EdgeS005G015082F01AtanSeries q11EdgeS005G015082F01AtanShifted
    q11EdgeS005G015082F01AtanIndex_exact q11EdgeS005G015082F01AtanRatio_exact q11EdgeS005G015082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082F01AtanSeries.lo = N3.frac (-21996009090716668085397591470614886455106278056306271482964957787370054385787965730205078121598111822055819677437559649252842643938828508193364285869591525) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76a8420868e90568
  have hBridge9 : q11EdgeS005G015082F01AtanSeries.hi = N3.frac (-21996009087283583040256383700226979147729938323067998290894877415214489057481588861042012738591643406719334650240361095313195505148056199199526314394448923) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_adcecb98237cd981
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-21996009090716668085397591470614886455106278056306271482964957787370054385787965730205078121598111822055819677437559649252842643938828508193364285869591525 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (824042543617403539298638571661317298618742184778420167686636871085003820744177183957987390755862956460432115477631049078147843232316082524655801812667748948319889149818839 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G015082F01AtanSeries.lo) = N3.frac (824042543617403539298638571661317298618742184778420167686636871085003820744177183957987390755862956460432115477631049078147843232316082524655801812667748948319889149818839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-21996009087283583040256383700226979147729938323067998290894877415214489057481588861042012738591643406719334650240361095313195505148056199199526314394448923 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (164808508723808112363446655515035577252384014105887205535317696862267699266216400429604247165778887038665520624050894682016602721281430583834192557557615134929388434273493 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G015082F01AtanSeries.hi) = N3.frac (164808508723808112363446655515035577252384014105887205535317696862267699266216400429604247165778887038665520624050894682016602721281430583834192557557615134929388434273493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082F01AtanShifted.lo = N3.frac (824042543617403539298638571661317298618742184778420167686636871085003820744177183957987390755862956460432115477631049078147843232316082524655801812667748948319889149818839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8cf9eb31ca98fff2
  have hBridge21 : q11EdgeS005G015082F01AtanShifted.hi = N3.frac (164808508723808112363446655515035577252384014105887205535317696862267699266216400429604247165778887038665520624050894682016602721281430583834192557557615134929388434273493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98df6ca249e0393e
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (824042543617403539298638571661317298618742184778420167686636871085003820744177183957987390755862956460432115477631049078147843232316082524655801812667748948319889149818839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (824042543617403539298638571661317298618742184778420167686636871085003820744177183957987390755862956460432115477631049078147843232316082524655801812667748948319889149818839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G015082F01AtanSeries.lo) = q11EdgeS005G015082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (164808508723808112363446655515035577252384014105887205535317696862267699266216400429604247165778887038665520624050894682016602721281430583834192557557615134929388434273493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (164808508723808112363446655515035577252384014105887205535317696862267699266216400429604247165778887038665520624050894682016602721281430583834192557557615134929388434273493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G015082F01AtanSeries.hi) = q11EdgeS005G015082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_80de7bb99b250d28 : q11EdgeS005G015082F01AtanPositive.lo = N3.frac (400654698758137613465971523876209502262494716702997720194364488847512992974621042261035546479237894003489675323162315630733133984278435026690801875514038774823661363874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_179f7bd11047a0a5 : q11EdgeS005G015082F01AtanPositive.hi = N3.frac (2003273493792325089857451951755643066639656848287830584241290576077425632491398875910976369147629674661276292316834682219418082158674526252981999412816827212389157663508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G015082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F01AtanPositive_exact : atanP q11EdgeS005G015082F01AtanMagnitude = q11EdgeS005G015082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082F01AtanMagnitude q11EdgeS005G015082F01AtanReduced q11EdgeS005G015082F01AtanShifted q11EdgeS005G015082F01AtanPositive
    q11EdgeS005G015082F01AtanReduced_exact q11EdgeS005G015082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F01AtanMagnitude = N3.frac (44566008669470791) (21959325250000000) := by simp only [q11EdgeS005G015082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (21959325250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 21959325250000000 < (44566008669470791 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G015082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (2 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS005G015082F01AtanShifted.lo = N3.frac (824042543617403539298638571661317298618742184778420167686636871085003820744177183957987390755862956460432115477631049078147843232316082524655801812667748948319889149818839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8cf9eb31ca98fff2
  have hBridge24 : q11EdgeS005G015082F01AtanShifted.hi = N3.frac (164808508723808112363446655515035577252384014105887205535317696862267699266216400429604247165778887038665520624050894682016602721281430583834192557557615134929388434273493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98df6ca249e0393e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (164808508723808112363446655515035577252384014105887205535317696862267699266216400429604247165778887038665520624050894682016602721281430583834192557557615134929388434273493 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (400654698758137613465971523876209502262494716702997720194364488847512992974621042261035546479237894003489675323162315630733133984278435026690801875514038774823661363874603 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082F01AtanShifted.hi) = N3.frac (400654698758137613465971523876209502262494716702997720194364488847512992974621042261035546479237894003489675323162315630733133984278435026690801875514038774823661363874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (824042543617403539298638571661317298618742184778420167686636871085003820744177183957987390755862956460432115477631049078147843232316082524655801812667748948319889149818839 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2003273493792325089857451951755643066639656848287830584241290576077425632491398875910976369147629674661276292316834682219418082158674526252981999412816827212389157663508521 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082F01AtanShifted.lo) = N3.frac (2003273493792325089857451951755643066639656848287830584241290576077425632491398875910976369147629674661276292316834682219418082158674526252981999412816827212389157663508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G015082F01AtanPositive.lo = N3.frac (400654698758137613465971523876209502262494716702997720194364488847512992974621042261035546479237894003489675323162315630733133984278435026690801875514038774823661363874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80de7bb99b250d28
  have hBridge46 : q11EdgeS005G015082F01AtanPositive.hi = N3.frac (2003273493792325089857451951755643066639656848287830584241290576077425632491398875910976369147629674661276292316834682219418082158674526252981999412816827212389157663508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_179f7bd11047a0a5
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (400654698758137613465971523876209502262494716702997720194364488847512992974621042261035546479237894003489675323162315630733133984278435026690801875514038774823661363874603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (400654698758137613465971523876209502262494716702997720194364488847512992974621042261035546479237894003489675323162315630733133984278435026690801875514038774823661363874603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082F01AtanShifted.hi) = q11EdgeS005G015082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2003273493792325089857451951755643066639656848287830584241290576077425632491398875910976369147629674661276292316834682219418082158674526252981999412816827212389157663508521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2003273493792325089857451951755643066639656848287830584241290576077425632491398875910976369147629674661276292316834682219418082158674526252981999412816827212389157663508521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082F01AtanShifted.lo) = q11EdgeS005G015082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G015082F01AtanValue_exact : atanI q11EdgeS005G015082F01AtanArgument = q11EdgeS005G015082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082F01AtanArgument q11EdgeS005G015082F01AtanMagnitude q11EdgeS005G015082F01AtanPositive q11EdgeS005G015082F01AtanValue
    q11EdgeS005G015082F01AtanMagnitude_exact q11EdgeS005G015082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F01AtanArgument = N3.frac (44566008669470791) (21959325250000000) := by simp only [q11EdgeS005G015082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (21959325250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 21959325250000000 ≤ (44566008669470791 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G015082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082F01AtanPositive.lo = N3.frac (400654698758137613465971523876209502262494716702997720194364488847512992974621042261035546479237894003489675323162315630733133984278435026690801875514038774823661363874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80de7bb99b250d28
  have hBridge10 : q11EdgeS005G015082F01AtanPositive.hi = N3.frac (2003273493792325089857451951755643066639656848287830584241290576077425632491398875910976369147629674661276292316834682219418082158674526252981999412816827212389157663508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_179f7bd11047a0a5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1223729956820 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (400654698758137613465971523876209502262494716702997720194364488847512992974621042261035546479237894003489675323162315630733133984278435026690801875514038774823661363874603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9555931702332401313731817804476260437459408957201874840797639019015021310667055056701865078983178397444134190972291535631529808089348751047166105480633553964986875772928 rfl
  have hInt13 : (400654698758137613465971523876209502262494716702997720194364488847512992974621042261035546479237894003489675323162315630733133984278435026690801875514038774823661363874603 : Int) * 1099511627776 < ((1223729956820 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 350429126727066306046483343068568670743201335583837806414756217611576645825681981380595257257004010955245540336678937464881632596962915726704746797994566446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS005G015082F01AtanPositive.lo) = N3.frac (1223729956820) 1099511627776 := root129_rdn_cert (1223729956820 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1223729956822 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2003273493792325089857451951755643066639656848287830584241290576077425632491398875910976369147629674661276292316834682219418082158674526252981999412816827212389157663508521 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47779670385894736351117712103096357737481224325875048929195325970276977181446556154779833980765849284993598236283825888491670963781685814009701396039216577758799956279295 rfl
  have hInt17 : (2003273493792325089857451951755643066639656848287830584241290576077425632491398875910976369147629674661276292316834682219418082158674526252981999412816827212389157663508521 : Int) * 1099511627776 ≤ (1223729956822 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1752145621761098800449958092262128298165822498379323357348573957182681358500298626031705777699170097478454774401972319114074141061479636574749863121336783422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS005G015082F01AtanPositive.hi) = N3.frac (1223729956822) 1099511627776 := root129_rup_cert (1223729956822 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G015082F01AtanValue.lo = N3.frac (305932489205) (274877906944) := by simp only [q11EdgeS005G015082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G015082F01AtanValue.hi = N3.frac (611864978411) (549755813888) := by simp only [q11EdgeS005G015082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1223729956820 : Int) * 274877906944 = (305932489205 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G015082F01AtanPositive.lo) = q11EdgeS005G015082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1223729956822 : Int) * 549755813888 = (611864978411 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G015082F01AtanPositive.hi) = q11EdgeS005G015082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G015082F01 : EV := ⟨⟨((513600198299 : Rat) / 549755813888), ((513600198381 : Rat) / 549755813888)⟩, ⟨((1940650649345 : Rat) / 2199023255552), ((1940650649493 : Rat) / 2199023255552)⟩, ⟨((305932489205 : Rat) / 274877906944), ((611864978411 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G015082F01AtU_exact : edge q11EdgeS005G015082F01U q11EdgeS005G015082Y = q11EdgeS005G015082F01 := by
  refine q11Edge082_exact q11EdgeS005G015082F01U q11EdgeS005G015082Y q11EdgeS005G015082F01LogArgument q11EdgeS005G015082F01AtanArgument q11EdgeS005G015082F01LogValue q11EdgeS005G015082F01AtanValue q11EdgeS005G015082F01
    q11EdgeS005G015082F01LogArgument_exact q11EdgeS005G015082F01AtanArgument_exact q11EdgeS005G015082F01LogValue_exact q11EdgeS005G015082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F01U = N3.frac (846754164719945029) (390560945858605000) := by simp only [q11EdgeS005G015082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (390560945858605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 390560945858605000 ≤ (846754164719945029 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G015082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082F01LogValue.lo = N3.frac (1940650649345) (1099511627776) := by simp only [q11EdgeS005G015082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082F01LogValue.hi = N3.frac (1940650649493) (1099511627776) := by simp only [q11EdgeS005G015082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1940650649345 : Int) * (2199023255552 : Int) = (1940650649345 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.lo) = N3.frac (1940650649345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1940650649493 : Int) * (2199023255552 : Int) = (1940650649493 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.hi) = N3.frac (1940650649493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082F01AtanValue.lo = N3.frac (305932489205) (274877906944) := by simp only [q11EdgeS005G015082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082F01AtanValue.hi = N3.frac (611864978411) (549755813888) := by simp only [q11EdgeS005G015082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1940650649345 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-258372606207 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.lo) - (1 : Rat)) = N3.frac (-258372606207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (846754164719945029 : Int) * (-258372606207 : Int) * (858852602653457978973224960000 : Int) = (-218778080355323569416504195003 : Int) * 390560945858605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.lo) - (1 : Rat))) = N3.frac (-218778080355323569416504195003) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1341957191646028092145664 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (305932489205 : Int) * (1341957191646028092145664 : Int) = (1595541870811243369984375 : Int) * 78112189171721 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082F01AtanValue.lo) = N3.frac (1595541870811243369984375) (1341957191646028092145664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1341957191646028092145664 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-218778080355323569416504195003 : Int) * 1341957191646028092145664 + (1595541870811243369984375 : Int) * 858852602653457978973224960000) * (858852602653457978973224960000 : Int) = (802368716963872187373495804997 : Int) * 858852602653457978973224960000 * 1341957191646028092145664 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F01AtanValue.lo)) = N3.frac (802368716963872187373495804997) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1940650649493 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-258372606059 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.hi) - (1 : Rat)) = N3.frac (-258372606059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (846754164719945029 : Int) * (-258372606059 : Int) * (858852602653457978973224960000 : Int) = (-218778080230003953037952330711 : Int) * 390560945858605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.hi) - (1 : Rat))) = N3.frac (-218778080230003953037952330711) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (611864978411 : Int) * (2683914383292056184291328 : Int) = (3191083741627702079715625 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082F01AtanValue.hi) = N3.frac (3191083741627702079715625) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-218778080230003953037952330711 : Int) * 2683914383292056184291328 + (3191083741627702079715625 : Int) * 858852602653457978973224960000) * (858852602653457978973224960000 : Int) = (802368717090860712471047669289 : Int) * 858852602653457978973224960000 * 2683914383292056184291328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F01AtanValue.hi)) = N3.frac (802368717090860712471047669289) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (858852602653457978973224960000 : Nat) := by decide +kernel
  have hInt79 : (1027200396598 : Int) * 858852602653457978973224960000 ≤ (802368716963872187373495804997 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (802368716963872187373495804997 : Int) * 1099511627776 < ((1027200396598 : Int)+1) * 858852602653457978973224960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F01AtanValue.lo))) = N3.frac (1027200396598) 1099511627776 := root129_rdn_cert (1027200396598 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (858852602653457978973224960000 : Nat) := by decide +kernel
  have hInt83 : ((1027200396762 : Int)-1) * 858852602653457978973224960000 < (802368717090860712471047669289 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (802368717090860712471047669289 : Int) * 1099511627776 ≤ (1027200396762 : Int) * 858852602653457978973224960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F01AtanValue.hi))) = N3.frac (1027200396762) 1099511627776 := root129_rup_cert (1027200396762 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082F01.g.lo = N3.frac (513600198299) (549755813888) := by simp only [q11EdgeS005G015082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1027200396598 : Int) * 549755813888 = (513600198299 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F01AtanValue.lo))) = q11EdgeS005G015082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082F01.g.hi = N3.frac (513600198381) (549755813888) := by simp only [q11EdgeS005G015082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1027200396762 : Int) * 549755813888 = (513600198381 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F01AtanValue.hi))) = q11EdgeS005G015082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082F01.l.lo = N3.frac (1940650649345) (2199023255552) := by simp only [q11EdgeS005G015082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1940650649345 : Int) * 2199023255552 = (1940650649345 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.lo) = q11EdgeS005G015082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082F01.l.hi = N3.frac (1940650649493) (2199023255552) := by simp only [q11EdgeS005G015082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1940650649493 : Int) * 2199023255552 = (1940650649493 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F01LogValue.hi) = q11EdgeS005G015082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082F01.a.lo = N3.frac (305932489205) (274877906944) := by simp only [q11EdgeS005G015082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (305932489205 : Int) * 274877906944 = (305932489205 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082F01AtanValue.lo = q11EdgeS005G015082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082F01.a.hi = N3.frac (611864978411) (549755813888) := by simp only [q11EdgeS005G015082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (611864978411 : Int) * 549755813888 = (611864978411 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082F01AtanValue.hi = q11EdgeS005G015082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082F01_exact : edge (q11EdgeS005G015082X + frequencyEdge 1) q11EdgeS005G015082Y = q11EdgeS005G015082F01 := by
  rw [q11EdgeS005G015082F01U_exact]
  exact q11EdgeS005G015082F01AtU_exact

end Li2Lean.P0.Q11Data
end
