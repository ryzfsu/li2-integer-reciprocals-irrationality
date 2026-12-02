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

def q11EdgeS005G015082F00U : Rat := ((456193218861340029 : Rat) / 390560945858605000)
def q11EdgeS005G015082F00LogArgument : Rat := ((382190772457209294047853289557720841 : Rat) / 152537852429968186100652546025000000)
def q11EdgeS005G015082F00AtanArgument : Rat := ((456193218861340029 : Rat) / 417227179750000000)
theorem q11EdgeS005G015082F00U_exact : q11EdgeS005G015082X + frequencyEdge 0 = q11EdgeS005G015082F00U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 2 + (1 : Int) * 390560945858605000) * (390560945858605000 : Int) = (456193218861340029 : Int) * 390560945858605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X + frequencyEdge 0) = N3.frac (456193218861340029) (390560945858605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082F00U = N3.frac (456193218861340029) (390560945858605000) := by simp only [q11EdgeS005G015082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (456193218861340029 : Int) * 390560945858605000 = (456193218861340029 : Int) * 390560945858605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X + frequencyEdge 0) = q11EdgeS005G015082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082F00LogArgument_exact : q11EdgeS005G015082F00U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082F00LogArgument := by
  have hBridge1 : q11EdgeS005G015082F00U = N3.frac (456193218861340029) (390560945858605000) := by simp only [q11EdgeS005G015082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (456193218861340029 : Int) * (456193218861340029 : Int) * (152537852429968186100652546025000000 : Int) = (208112252935070483985353289557720841 : Int) * 390560945858605000 * 390560945858605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F00U * q11EdgeS005G015082F00U) = N3.frac (208112252935070483985353289557720841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00U ^ 2) = (q11EdgeS005G015082F00U * q11EdgeS005G015082F00U) := pow_two q11EdgeS005G015082F00U
  have hBridge8 : (q11EdgeS005G015082F00U ^ 2) = N3.frac (208112252935070483985353289557720841) (152537852429968186100652546025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((208112252935070483985353289557720841 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 152537852429968186100652546025000000) * (152537852429968186100652546025000000 : Int) = (382190772457209294047853289557720841 : Int) * 152537852429968186100652546025000000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082F00U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (382190772457209294047853289557720841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082F00LogArgument = N3.frac (382190772457209294047853289557720841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (382190772457209294047853289557720841 : Int) * 152537852429968186100652546025000000 = (382190772457209294047853289557720841 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082F00U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082F00AtanArgument_exact : q11EdgeS005G015082F00U / q11EdgeS005G015082Y = q11EdgeS005G015082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G015082F00U = N3.frac (456193218861340029) (390560945858605000) := by simp only [q11EdgeS005G015082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (456193218861340029 : Int) * 78112189171721 * (417227179750000000 : Int) = (456193218861340029 : Int) * 390560945858605000 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F00U / q11EdgeS005G015082Y) = N3.frac (456193218861340029) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082F00AtanArgument = N3.frac (456193218861340029) (417227179750000000) := by simp only [q11EdgeS005G015082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (456193218861340029 : Int) * 417227179750000000 = (456193218861340029 : Int) * 417227179750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082F00U / q11EdgeS005G015082Y) = q11EdgeS005G015082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082F00LogK : Int := 1
def q11EdgeS005G015082F00LogDown : Rat := ((1377439080369 : Rat) / 1099511627776)
def q11EdgeS005G015082F00LogUp : Rat := ((688719540185 : Rat) / 549755813888)
def q11EdgeS005G015082F00LogY : Rat := ((277927452593 : Rat) / 2476950708145)
theorem q11EdgeS005G015082F00LogK_exact : logRed q11EdgeS005G015082F00LogArgument = q11EdgeS005G015082F00LogK := by
  have hBridge1 : q11EdgeS005G015082F00LogArgument = N3.frac (382190772457209294047853289557720841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (152537852429968186100652546025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-66784964830537976176773087326159239 : Int) * 382190772457209294047853289557720841 + (167332874368540684880298951096168203 : Int) * 152537852429968186100652546025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082F00LogArgument.num = (382190772457209294047853289557720841 : Int) ∧ q11EdgeS005G015082F00LogArgument.den = (152537852429968186100652546025000000 : Nat) := N3.canonical hInt2 (-66784964830537976176773087326159239) (167332874368540684880298951096168203) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 118 ≤ 382190772457209294047853289557720841 := by decide +kernel
  have hInt6 : (382190772457209294047853289557720841 : Nat) < 2 ^ (118 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 382190772457209294047853289557720841 = 118 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 152537852429968186100652546025000000 := by decide +kernel
  have hInt9 : (152537852429968186100652546025000000 : Nat) < 2 ^ (116 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 152537852429968186100652546025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (610151409719872744402610184100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (382190772457209294047853289557720841 : Int) * 1 * (610151409719872744402610184100000000 : Int) = (382190772457209294047853289557720841 : Int) * 152537852429968186100652546025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F00LogArgument / pow2z (2 : Int)) = N3.frac (382190772457209294047853289557720841) (610151409719872744402610184100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (610151409719872744402610184100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (382190772457209294047853289557720841 : Int) * 3 ≤ (4 : Int) * 610151409719872744402610184100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082F00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (610151409719872744402610184100000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (382190772457209294047853289557720841 : Int) * 3 < (2 : Int) * 610151409719872744402610184100000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G015082F00LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (118 : Int) - 116 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382190772457209294047853289557720841 : Int) - (Nat.log2 152537852429968186100652546025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G015082F00LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS005G015082F00LogDown_exact : rdn (q11EdgeS005G015082F00LogArgument / pow2z q11EdgeS005G015082F00LogK) = q11EdgeS005G015082F00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G015082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G015082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F00LogArgument = N3.frac (382190772457209294047853289557720841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (305075704859936372201305092050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (382190772457209294047853289557720841 : Int) * 1 * (305075704859936372201305092050000000 : Int) = (382190772457209294047853289557720841 : Int) * 152537852429968186100652546025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F00LogArgument / pow2z q11EdgeS005G015082F00LogK) = N3.frac (382190772457209294047853289557720841) (305075704859936372201305092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (305075704859936372201305092050000000 : Nat) := by decide +kernel
  have hInt17 : (1377439080369 : Int) * 305075704859936372201305092050000000 ≤ (382190772457209294047853289557720841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (382190772457209294047853289557720841 : Int) * 1099511627776 < ((1377439080369 : Int)+1) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082F00LogArgument / pow2z q11EdgeS005G015082F00LogK)) = N3.frac (1377439080369) 1099511627776 := root129_rdn_cert (1377439080369 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082F00LogDown = N3.frac (1377439080369) (1099511627776) := by simp only [q11EdgeS005G015082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1377439080369 : Int) * 1099511627776 = (1377439080369 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082F00LogArgument / pow2z q11EdgeS005G015082F00LogK)) = q11EdgeS005G015082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082F00LogUp_exact : rup (q11EdgeS005G015082F00LogArgument / pow2z q11EdgeS005G015082F00LogK) = q11EdgeS005G015082F00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G015082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G015082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F00LogArgument = N3.frac (382190772457209294047853289557720841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (305075704859936372201305092050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (382190772457209294047853289557720841 : Int) * 1 * (305075704859936372201305092050000000 : Int) = (382190772457209294047853289557720841 : Int) * 152537852429968186100652546025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F00LogArgument / pow2z q11EdgeS005G015082F00LogK) = N3.frac (382190772457209294047853289557720841) (305075704859936372201305092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (305075704859936372201305092050000000 : Nat) := by decide +kernel
  have hInt17 : ((1377439080370 : Int)-1) * 305075704859936372201305092050000000 < (382190772457209294047853289557720841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (382190772457209294047853289557720841 : Int) * 1099511627776 ≤ (1377439080370 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082F00LogArgument / pow2z q11EdgeS005G015082F00LogK)) = N3.frac (1377439080370) 1099511627776 := root129_rup_cert (1377439080370 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082F00LogUp = N3.frac (688719540185) (549755813888) := by simp only [q11EdgeS005G015082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1377439080370 : Int) * 549755813888 = (688719540185 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082F00LogArgument / pow2z q11EdgeS005G015082F00LogK)) = q11EdgeS005G015082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082F00LogY_exact : logCoordinate q11EdgeS005G015082F00LogDown = q11EdgeS005G015082F00LogY := by
  have hBridge1 : q11EdgeS005G015082F00LogDown = N3.frac (1377439080369) (1099511627776) := by simp only [q11EdgeS005G015082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1377439080369 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (277927452593 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082F00LogDown - (1 : Rat)) = N3.frac (277927452593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1377439080369 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2476950708145 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082F00LogDown + (1 : Rat)) = N3.frac (2476950708145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (277927452593 : Int) * 1099511627776 * (2476950708145 : Int) = (277927452593 : Int) * 1099511627776 * (2476950708145 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082F00LogDown - (1 : Rat)) / (q11EdgeS005G015082F00LogDown + (1 : Rat))) = N3.frac (277927452593) (2476950708145) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082F00LogDown = ((q11EdgeS005G015082F00LogDown - (1 : Rat)) / (q11EdgeS005G015082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082F00LogDown = N3.frac (277927452593) (2476950708145) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (277927452593 : Int) * 2476950708145 = (277927452593 : Int) * 2476950708145 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082F00LogDown = q11EdgeS005G015082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082F00LogH0 : Rat := ((864254115210332355161331150557218739498014832119866256630437993570498235830337447292306507508671177768507227162297306755380516 : Rat) / 860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875)
def q11EdgeS005G015082F00LogH1 : Rat := ((47114086279038488281092704588680801505098062659494769723658656846112631685024313413224430488118934209 : Rat) / 140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875)
def q11EdgeS005G015082F00LogH2 : Rat := ((4614193263272599406733683485036676187073335558311194028675119422366351254816 : Rat) / 22863324445044127043424174536596711093229436792303389878745322772249349671875)
def q11EdgeS005G015082F00LogH3 : Rat := ((3763397362760752239280104871395371216469479743266863 : Rat) / 26085711756905175169467892621283144941632164399083125)
def q11EdgeS005G015082F00LogH4 : Rat := ((68183325936523695024564116 : Rat) / 607393196247421679964761475)
def q11EdgeS005G015082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082F00LogP1 : Rat := ((77243668904834262423649 : Rat) / 6135284810580016969341025)
def q11EdgeS005G015082F00LogP2 : Rat := ((5966584385879659542079479864812904703554475201 : Rat) / 37641719706933874703416872469384047534822748050625)
def q11EdgeS005G015082F00LogP3 : Rat := ((460880868795642291607301843352568887201274263105441878050286526428449 : Rat) / 230942671162061889327516914511077889830600371639428180593387098709589390625)
def q11EdgeS005G015082F00LogP4 : Rat := ((35600129233822954001549150890600656508407771845660101231951789952194694534486983354523990401 : Rat) / 1416899062495374026089955709889086719063399903653339601868599839102211391362818591172307237562890625)
def q11EdgeS005G015082F00LogP5 : Rat := ((2749884595506731307147711269506994874543073131218636662569954790773507763771572663443670689607906094944653071393249 : Rat) / 8693079296252934457628955382376788491683853406774031494436366223559113739514457693750423145560781281976433092880900400390625)
def q11EdgeS005G015082F00LogP6 : Rat := ((212411175221826044580011433598782698842172335407905841279724268823790566844203870392845713569895282870729684988127325114683099739916545601 : Rat) / 53334517363468252203470356042138314730546092515023061184890921126357930253858244398763281102257248941409184950392277854289608052631415787558837890625)
theorem q11EdgeS005G015082F00LogH6_exact : hsum (q11EdgeS005G015082F00LogY ^ 2) 6 0 = q11EdgeS005G015082F00LogH6 := by
  have hBridge1 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge8 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082F00LogH5_exact : hsum (q11EdgeS005G015082F00LogY ^ 2) 5 1 = q11EdgeS005G015082F00LogH5 := by
  have hBridge1 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge8 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (77243668904834262423649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6135284810580016969341025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH6)) = q11EdgeS005G015082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F00LogY ^ 2) 5 0 q11EdgeS005G015082F00LogH6 q11EdgeS005G015082F00LogH5 q11EdgeS005G015082F00LogH6_exact hBridge32
theorem q11EdgeS005G015082F00LogH4_exact : hsum (q11EdgeS005G015082F00LogY ^ 2) 4 2 = q11EdgeS005G015082F00LogH4 := by
  have hBridge1 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge8 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F00LogH4 = N3.frac (68183325936523695024564116) (607393196247421679964761475) := by simp only [q11EdgeS005G015082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67488132916380186662751275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (77243668904834262423649 : Int) * (1 : Int) * (67488132916380186662751275 : Int) = (77243668904834262423649 : Int) * 6135284810580016969341025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH5) = N3.frac (77243668904834262423649) (67488132916380186662751275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67488132916380186662751275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (607393196247421679964761475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67488132916380186662751275 + (77243668904834262423649 : Int) * 9) * (607393196247421679964761475 : Int) = (68183325936523695024564116 : Int) * 9 * 67488132916380186662751275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH5)) = N3.frac (68183325936523695024564116) (607393196247421679964761475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (607393196247421679964761475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (607393196247421679964761475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68183325936523695024564116 : Int) * 607393196247421679964761475 = (68183325936523695024564116 : Int) * 607393196247421679964761475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH5)) = q11EdgeS005G015082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F00LogY ^ 2) 4 1 q11EdgeS005G015082F00LogH5 q11EdgeS005G015082F00LogH4 q11EdgeS005G015082F00LogH5_exact hBridge32
theorem q11EdgeS005G015082F00LogH3_exact : hsum (q11EdgeS005G015082F00LogY ^ 2) 3 3 = q11EdgeS005G015082F00LogH3 := by
  have hBridge1 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge8 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F00LogH3 = N3.frac (3763397362760752239280104871395371216469479743266863) (26085711756905175169467892621283144941632164399083125) := by simp only [q11EdgeS005G015082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F00LogH4 = N3.frac (68183325936523695024564116) (607393196247421679964761475) := by simp only [q11EdgeS005G015082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (607393196247421679964761475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3726530250986453595638270374469020705947452057011875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (77243668904834262423649 : Int) * (68183325936523695024564116 : Int) * (3726530250986453595638270374469020705947452057011875 : Int) = (5266730253471234805976356703764358646003955179284 : Int) * 6135284810580016969341025 * 607393196247421679964761475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH4) = N3.frac (5266730253471234805976356703764358646003955179284) (3726530250986453595638270374469020705947452057011875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3726530250986453595638270374469020705947452057011875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26085711756905175169467892621283144941632164399083125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3726530250986453595638270374469020705947452057011875 + (5266730253471234805976356703764358646003955179284 : Int) * 7) * (26085711756905175169467892621283144941632164399083125 : Int) = (3763397362760752239280104871395371216469479743266863 : Int) * 7 * 3726530250986453595638270374469020705947452057011875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH4)) = N3.frac (3763397362760752239280104871395371216469479743266863) (26085711756905175169467892621283144941632164399083125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26085711756905175169467892621283144941632164399083125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26085711756905175169467892621283144941632164399083125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3763397362760752239280104871395371216469479743266863 : Int) * 26085711756905175169467892621283144941632164399083125 = (3763397362760752239280104871395371216469479743266863 : Int) * 26085711756905175169467892621283144941632164399083125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH4)) = q11EdgeS005G015082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F00LogY ^ 2) 3 2 q11EdgeS005G015082F00LogH4 q11EdgeS005G015082F00LogH3 q11EdgeS005G015082F00LogH4_exact hBridge32
theorem q11EdgeS005G015082F00LogH2_exact : hsum (q11EdgeS005G015082F00LogY ^ 2) 2 4 = q11EdgeS005G015082F00LogH2 := by
  have hBridge1 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge8 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F00LogH2 = N3.frac (4614193263272599406733683485036676187073335558311194028675119422366351254816) (22863324445044127043424174536596711093229436792303389878745322772249349671875) := by simp only [q11EdgeS005G015082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F00LogH3 = N3.frac (3763397362760752239280104871395371216469479743266863) (26085711756905175169467892621283144941632164399083125) := by simp only [q11EdgeS005G015082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26085711756905175169467892621283144941632164399083125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22863324445044127043424174536596711093229436792303389878745322772249349671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (77243668904834262423649 : Int) * (3763397362760752239280104871395371216469479743266863 : Int) * (22863324445044127043424174536596711093229436792303389878745322772249349671875 : Int) = (41528374263773998048848577717333968427448199850516052926054867916481320441 : Int) * 6135284810580016969341025 * 26085711756905175169467892621283144941632164399083125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH3) = N3.frac (41528374263773998048848577717333968427448199850516052926054867916481320441) (22863324445044127043424174536596711093229436792303389878745322772249349671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22863324445044127043424174536596711093229436792303389878745322772249349671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22863324445044127043424174536596711093229436792303389878745322772249349671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22863324445044127043424174536596711093229436792303389878745322772249349671875 + (41528374263773998048848577717333968427448199850516052926054867916481320441 : Int) * 5) * (22863324445044127043424174536596711093229436792303389878745322772249349671875 : Int) = (4614193263272599406733683485036676187073335558311194028675119422366351254816 : Int) * 5 * 22863324445044127043424174536596711093229436792303389878745322772249349671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH3)) = N3.frac (4614193263272599406733683485036676187073335558311194028675119422366351254816) (22863324445044127043424174536596711093229436792303389878745322772249349671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22863324445044127043424174536596711093229436792303389878745322772249349671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22863324445044127043424174536596711093229436792303389878745322772249349671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4614193263272599406733683485036676187073335558311194028675119422366351254816 : Int) * 22863324445044127043424174536596711093229436792303389878745322772249349671875 = (4614193263272599406733683485036676187073335558311194028675119422366351254816 : Int) * 22863324445044127043424174536596711093229436792303389878745322772249349671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH3)) = q11EdgeS005G015082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F00LogY ^ 2) 2 3 q11EdgeS005G015082F00LogH3 q11EdgeS005G015082F00LogH2 q11EdgeS005G015082F00LogH3_exact hBridge32
theorem q11EdgeS005G015082F00LogH1_exact : hsum (q11EdgeS005G015082F00LogY ^ 2) 1 5 = q11EdgeS005G015082F00LogH1 := by
  have hBridge1 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge8 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F00LogH1 = N3.frac (47114086279038488281092704588680801505098062659494769723658656846112631685024313413224430488118934209) (140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875) := by simp only [q11EdgeS005G015082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F00LogH2 = N3.frac (4614193263272599406733683485036676187073335558311194028675119422366351254816) (22863324445044127043424174536596711093229436792303389878745322772249349671875) := by simp only [q11EdgeS005G015082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22863324445044127043424174536596711093229436792303389878745322772249349671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (77243668904834262423649 : Int) * (4614193263272599406733683485036676187073335558311194028675119422366351254816 : Int) * (140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 : Int) = (356417216691145420124166162340939776005865838934562861994862155739655770051299904538291648543543584 : Int) * 6135284810580016969341025 * 22863324445044127043424174536596711093229436792303389878745322772249349671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH2) = N3.frac (356417216691145420124166162340939776005865838934562861994862155739655770051299904538291648543543584) (140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 + (356417216691145420124166162340939776005865838934562861994862155739655770051299904538291648543543584 : Int) * 3) * (140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 : Int) = (47114086279038488281092704588680801505098062659494769723658656846112631685024313413224430488118934209 : Int) * 3 * 140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH2)) = N3.frac (47114086279038488281092704588680801505098062659494769723658656846112631685024313413224430488118934209) (140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47114086279038488281092704588680801505098062659494769723658656846112631685024313413224430488118934209 : Int) * 140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 = (47114086279038488281092704588680801505098062659494769723658656846112631685024313413224430488118934209 : Int) * 140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH2)) = q11EdgeS005G015082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F00LogY ^ 2) 1 4 q11EdgeS005G015082F00LogH2 q11EdgeS005G015082F00LogH1 q11EdgeS005G015082F00LogH2_exact hBridge32
theorem q11EdgeS005G015082F00LogH0_exact : hsum (q11EdgeS005G015082F00LogY ^ 2) 0 6 = q11EdgeS005G015082F00LogH0 := by
  have hBridge1 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge8 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F00LogH0 = N3.frac (864254115210332355161331150557218739498014832119866256630437993570498235830337447292306507508671177768507227162297306755380516) (860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875) := by simp only [q11EdgeS005G015082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F00LogH1 = N3.frac (47114086279038488281092704588680801505098062659494769723658656846112631685024313413224430488118934209) (140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875) := by simp only [q11EdgeS005G015082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (77243668904834262423649 : Int) * (47114086279038488281092704588680801505098062659494769723658656846112631685024313413224430488118934209 : Int) * (860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 : Int) = (3639264881291843856064567701916678821313344849237138681237737438145975618406135611014616098153830852840350967088167116708641 : Int) * 6135284810580016969341025 * 140273007187042028582905615279019585187276590461680620584991384071118927744919040526058416518726171875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH1) = N3.frac (3639264881291843856064567701916678821313344849237138681237737438145975618406135611014616098153830852840350967088167116708641) (860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 + (3639264881291843856064567701916678821313344849237138681237737438145975618406135611014616098153830852840350967088167116708641 : Int) * 1) * (860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 : Int) = (864254115210332355161331150557218739498014832119866256630437993570498235830337447292306507508671177768507227162297306755380516 : Int) * 1 * 860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH1)) = N3.frac (864254115210332355161331150557218739498014832119866256630437993570498235830337447292306507508671177768507227162297306755380516) (860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (864254115210332355161331150557218739498014832119866256630437993570498235830337447292306507508671177768507227162297306755380516 : Int) * 860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 = (864254115210332355161331150557218739498014832119866256630437993570498235830337447292306507508671177768507227162297306755380516 : Int) * 860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082F00LogY ^ 2) * q11EdgeS005G015082F00LogH1)) = q11EdgeS005G015082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F00LogY ^ 2) 0 5 q11EdgeS005G015082F00LogH1 q11EdgeS005G015082F00LogH0 q11EdgeS005G015082F00LogH1_exact hBridge32
theorem q11EdgeS005G015082F00LogP0_exact : (q11EdgeS005G015082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082F00LogP0 := by
  have hBridge1 : q11EdgeS005G015082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082F00LogP1_exact : (q11EdgeS005G015082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082F00LogP1 := by
  have hBridge1 : q11EdgeS005G015082F00LogP1 = N3.frac (77243668904834262423649) (6135284810580016969341025) := by simp only [q11EdgeS005G015082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge10 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (77243668904834262423649 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 1 * 6135284810580016969341025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F00LogP0 * (q11EdgeS005G015082F00LogY ^ 2)) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (77243668904834262423649 : Int) * 6135284810580016969341025 = (77243668904834262423649 : Int) * 6135284810580016969341025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F00LogP0 * (q11EdgeS005G015082F00LogY ^ 2)) = q11EdgeS005G015082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F00LogY ^ 2) 0 q11EdgeS005G015082F00LogP0 q11EdgeS005G015082F00LogP1 q11EdgeS005G015082F00LogP0_exact hBridge19
theorem q11EdgeS005G015082F00LogP2_exact : (q11EdgeS005G015082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082F00LogP2 := by
  have hBridge1 : q11EdgeS005G015082F00LogP2 = N3.frac (5966584385879659542079479864812904703554475201) (37641719706933874703416872469384047534822748050625) := by simp only [q11EdgeS005G015082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F00LogP1 = N3.frac (77243668904834262423649) (6135284810580016969341025) := by simp only [q11EdgeS005G015082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge10 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge9.trans hBridge8
  have hInt11 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37641719706933874703416872469384047534822748050625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (77243668904834262423649 : Int) * (77243668904834262423649 : Int) * (37641719706933874703416872469384047534822748050625 : Int) = (5966584385879659542079479864812904703554475201 : Int) * 6135284810580016969341025 * 6135284810580016969341025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F00LogP1 * (q11EdgeS005G015082F00LogY ^ 2)) = N3.frac (5966584385879659542079479864812904703554475201) (37641719706933874703416872469384047534822748050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37641719706933874703416872469384047534822748050625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37641719706933874703416872469384047534822748050625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5966584385879659542079479864812904703554475201 : Int) * 37641719706933874703416872469384047534822748050625 = (5966584385879659542079479864812904703554475201 : Int) * 37641719706933874703416872469384047534822748050625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F00LogP1 * (q11EdgeS005G015082F00LogY ^ 2)) = q11EdgeS005G015082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F00LogY ^ 2) 1 q11EdgeS005G015082F00LogP1 q11EdgeS005G015082F00LogP2 q11EdgeS005G015082F00LogP1_exact hBridge19
theorem q11EdgeS005G015082F00LogP3_exact : (q11EdgeS005G015082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082F00LogP3 := by
  have hBridge1 : q11EdgeS005G015082F00LogP3 = N3.frac (460880868795642291607301843352568887201274263105441878050286526428449) (230942671162061889327516914511077889830600371639428180593387098709589390625) := by simp only [q11EdgeS005G015082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F00LogP2 = N3.frac (5966584385879659542079479864812904703554475201) (37641719706933874703416872469384047534822748050625) := by simp only [q11EdgeS005G015082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge10 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge9.trans hBridge8
  have hInt11 : (37641719706933874703416872469384047534822748050625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (230942671162061889327516914511077889830600371639428180593387098709589390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5966584385879659542079479864812904703554475201 : Int) * (77243668904834262423649 : Int) * (230942671162061889327516914511077889830600371639428180593387098709589390625 : Int) = (460880868795642291607301843352568887201274263105441878050286526428449 : Int) * 37641719706933874703416872469384047534822748050625 * 6135284810580016969341025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F00LogP2 * (q11EdgeS005G015082F00LogY ^ 2)) = N3.frac (460880868795642291607301843352568887201274263105441878050286526428449) (230942671162061889327516914511077889830600371639428180593387098709589390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230942671162061889327516914511077889830600371639428180593387098709589390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (230942671162061889327516914511077889830600371639428180593387098709589390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (460880868795642291607301843352568887201274263105441878050286526428449 : Int) * 230942671162061889327516914511077889830600371639428180593387098709589390625 = (460880868795642291607301843352568887201274263105441878050286526428449 : Int) * 230942671162061889327516914511077889830600371639428180593387098709589390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F00LogP2 * (q11EdgeS005G015082F00LogY ^ 2)) = q11EdgeS005G015082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F00LogY ^ 2) 2 q11EdgeS005G015082F00LogP2 q11EdgeS005G015082F00LogP3 q11EdgeS005G015082F00LogP2_exact hBridge19
theorem q11EdgeS005G015082F00LogP4_exact : (q11EdgeS005G015082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082F00LogP4 := by
  have hBridge1 : q11EdgeS005G015082F00LogP4 = N3.frac (35600129233822954001549150890600656508407771845660101231951789952194694534486983354523990401) (1416899062495374026089955709889086719063399903653339601868599839102211391362818591172307237562890625) := by simp only [q11EdgeS005G015082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F00LogP3 = N3.frac (460880868795642291607301843352568887201274263105441878050286526428449) (230942671162061889327516914511077889830600371639428180593387098709589390625) := by simp only [q11EdgeS005G015082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge10 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge9.trans hBridge8
  have hInt11 : (230942671162061889327516914511077889830600371639428180593387098709589390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1416899062495374026089955709889086719063399903653339601868599839102211391362818591172307237562890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (460880868795642291607301843352568887201274263105441878050286526428449 : Int) * (77243668904834262423649 : Int) * (1416899062495374026089955709889086719063399903653339601868599839102211391362818591172307237562890625 : Int) = (35600129233822954001549150890600656508407771845660101231951789952194694534486983354523990401 : Int) * 230942671162061889327516914511077889830600371639428180593387098709589390625 * 6135284810580016969341025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F00LogP3 * (q11EdgeS005G015082F00LogY ^ 2)) = N3.frac (35600129233822954001549150890600656508407771845660101231951789952194694534486983354523990401) (1416899062495374026089955709889086719063399903653339601868599839102211391362818591172307237562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1416899062495374026089955709889086719063399903653339601868599839102211391362818591172307237562890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1416899062495374026089955709889086719063399903653339601868599839102211391362818591172307237562890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35600129233822954001549150890600656508407771845660101231951789952194694534486983354523990401 : Int) * 1416899062495374026089955709889086719063399903653339601868599839102211391362818591172307237562890625 = (35600129233822954001549150890600656508407771845660101231951789952194694534486983354523990401 : Int) * 1416899062495374026089955709889086719063399903653339601868599839102211391362818591172307237562890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F00LogP3 * (q11EdgeS005G015082F00LogY ^ 2)) = q11EdgeS005G015082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F00LogY ^ 2) 3 q11EdgeS005G015082F00LogP3 q11EdgeS005G015082F00LogP4 q11EdgeS005G015082F00LogP3_exact hBridge19
theorem q11EdgeS005G015082F00LogP5_exact : (q11EdgeS005G015082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082F00LogP5 := by
  have hBridge1 : q11EdgeS005G015082F00LogP5 = N3.frac (2749884595506731307147711269506994874543073131218636662569954790773507763771572663443670689607906094944653071393249) (8693079296252934457628955382376788491683853406774031494436366223559113739514457693750423145560781281976433092880900400390625) := by simp only [q11EdgeS005G015082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F00LogP4 = N3.frac (35600129233822954001549150890600656508407771845660101231951789952194694534486983354523990401) (1416899062495374026089955709889086719063399903653339601868599839102211391362818591172307237562890625) := by simp only [q11EdgeS005G015082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge10 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge9.trans hBridge8
  have hInt11 : (1416899062495374026089955709889086719063399903653339601868599839102211391362818591172307237562890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8693079296252934457628955382376788491683853406774031494436366223559113739514457693750423145560781281976433092880900400390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (35600129233822954001549150890600656508407771845660101231951789952194694534486983354523990401 : Int) * (77243668904834262423649 : Int) * (8693079296252934457628955382376788491683853406774031494436366223559113739514457693750423145560781281976433092880900400390625 : Int) = (2749884595506731307147711269506994874543073131218636662569954790773507763771572663443670689607906094944653071393249 : Int) * 1416899062495374026089955709889086719063399903653339601868599839102211391362818591172307237562890625 * 6135284810580016969341025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F00LogP4 * (q11EdgeS005G015082F00LogY ^ 2)) = N3.frac (2749884595506731307147711269506994874543073131218636662569954790773507763771572663443670689607906094944653071393249) (8693079296252934457628955382376788491683853406774031494436366223559113739514457693750423145560781281976433092880900400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8693079296252934457628955382376788491683853406774031494436366223559113739514457693750423145560781281976433092880900400390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8693079296252934457628955382376788491683853406774031494436366223559113739514457693750423145560781281976433092880900400390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2749884595506731307147711269506994874543073131218636662569954790773507763771572663443670689607906094944653071393249 : Int) * 8693079296252934457628955382376788491683853406774031494436366223559113739514457693750423145560781281976433092880900400390625 = (2749884595506731307147711269506994874543073131218636662569954790773507763771572663443670689607906094944653071393249 : Int) * 8693079296252934457628955382376788491683853406774031494436366223559113739514457693750423145560781281976433092880900400390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F00LogP4 * (q11EdgeS005G015082F00LogY ^ 2)) = q11EdgeS005G015082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F00LogY ^ 2) 4 q11EdgeS005G015082F00LogP4 q11EdgeS005G015082F00LogP5 q11EdgeS005G015082F00LogP4_exact hBridge19
theorem q11EdgeS005G015082F00LogP6_exact : (q11EdgeS005G015082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082F00LogP6 := by
  have hBridge1 : q11EdgeS005G015082F00LogP6 = N3.frac (212411175221826044580011433598782698842172335407905841279724268823790566844203870392845713569895282870729684988127325114683099739916545601) (53334517363468252203470356042138314730546092515023061184890921126357930253858244398763281102257248941409184950392277854289608052631415787558837890625) := by simp only [q11EdgeS005G015082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F00LogP5 = N3.frac (2749884595506731307147711269506994874543073131218636662569954790773507763771572663443670689607906094944653071393249) (8693079296252934457628955382376788491683853406774031494436366223559113739514457693750423145560781281976433092880900400390625) := by simp only [q11EdgeS005G015082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge10 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge9.trans hBridge8
  have hInt11 : (8693079296252934457628955382376788491683853406774031494436366223559113739514457693750423145560781281976433092880900400390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (53334517363468252203470356042138314730546092515023061184890921126357930253858244398763281102257248941409184950392277854289608052631415787558837890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2749884595506731307147711269506994874543073131218636662569954790773507763771572663443670689607906094944653071393249 : Int) * (77243668904834262423649 : Int) * (53334517363468252203470356042138314730546092515023061184890921126357930253858244398763281102257248941409184950392277854289608052631415787558837890625 : Int) = (212411175221826044580011433598782698842172335407905841279724268823790566844203870392845713569895282870729684988127325114683099739916545601 : Int) * 8693079296252934457628955382376788491683853406774031494436366223559113739514457693750423145560781281976433092880900400390625 * 6135284810580016969341025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F00LogP5 * (q11EdgeS005G015082F00LogY ^ 2)) = N3.frac (212411175221826044580011433598782698842172335407905841279724268823790566844203870392845713569895282870729684988127325114683099739916545601) (53334517363468252203470356042138314730546092515023061184890921126357930253858244398763281102257248941409184950392277854289608052631415787558837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53334517363468252203470356042138314730546092515023061184890921126357930253858244398763281102257248941409184950392277854289608052631415787558837890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (53334517363468252203470356042138314730546092515023061184890921126357930253858244398763281102257248941409184950392277854289608052631415787558837890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (212411175221826044580011433598782698842172335407905841279724268823790566844203870392845713569895282870729684988127325114683099739916545601 : Int) * 53334517363468252203470356042138314730546092515023061184890921126357930253858244398763281102257248941409184950392277854289608052631415787558837890625 = (212411175221826044580011433598782698842172335407905841279724268823790566844203870392845713569895282870729684988127325114683099739916545601 : Int) * 53334517363468252203470356042138314730546092515023061184890921126357930253858244398763281102257248941409184950392277854289608052631415787558837890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F00LogP5 * (q11EdgeS005G015082F00LogY ^ 2)) = q11EdgeS005G015082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F00LogY ^ 2) 5 q11EdgeS005G015082F00LogP5 q11EdgeS005G015082F00LogP6 q11EdgeS005G015082F00LogP5_exact hBridge19
def q11EdgeS005G015082F00LogPositive : QI := ⟨((126238656007 : Rat) / 137438953472), ((252477312015 : Rat) / 274877906944)⟩
theorem q11EdgeS005G015082F00LogPositive_exact : logPos q11EdgeS005G015082F00LogArgument q11EdgeS005G015082F00LogK = q11EdgeS005G015082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082F00LogArgument q11EdgeS005G015082F00LogK q11EdgeS005G015082F00LogDown q11EdgeS005G015082F00LogUp q11EdgeS005G015082F00LogY q11EdgeS005G015082F00LogH0 q11EdgeS005G015082F00LogP6 q11EdgeS005G015082F00LogPositive
    q11EdgeS005G015082F00LogDown_exact q11EdgeS005G015082F00LogUp_exact q11EdgeS005G015082F00LogY_exact q11EdgeS005G015082F00LogH0_exact q11EdgeS005G015082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F00LogDown = N3.frac (1377439080369) (1099511627776) := by simp only [q11EdgeS005G015082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082F00LogUp = N3.frac (688719540185) (549755813888) := by simp only [q11EdgeS005G015082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082F00LogY = N3.frac (277927452593) (2476950708145) := by simp only [q11EdgeS005G015082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082F00LogH0 = N3.frac (864254115210332355161331150557218739498014832119866256630437993570498235830337447292306507508671177768507227162297306755380516) (860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875) := by simp only [q11EdgeS005G015082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082F00LogP6 = N3.frac (212411175221826044580011433598782698842172335407905841279724268823790566844203870392845713569895282870729684988127325114683099739916545601) (53334517363468252203470356042138314730546092515023061184890921126357930253858244398763281102257248941409184950392277854289608052631415787558837890625) := by simp only [q11EdgeS005G015082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1377439080369 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2476950708145 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2476950708145 ≤ (277927452593 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G015082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (277927452593 : Int) * (864254115210332355161331150557218739498014832119866256630437993570498235830337447292306507508671177768507227162297306755380516 : Int) * (2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875 : Int) = (240199944633424805862874902213265556755765733871604982733156427378890687242126244873525153079241607295682267905527266640227597008265877988 : Int) * 2476950708145 * 860614850329040511305266582855302060676701487270629117949200256132352260211931311681291891410517346915666876195209139638671875 := by decide +kernel
  have hBridge21 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogH0) = N3.frac (240199944633424805862874902213265556755765733871604982733156427378890687242126244873525153079241607295682267905527266640227597008265877988) (2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (240199944633424805862874902213265556755765733871604982733156427378890687242126244873525153079241607295682267905527266640227597008265877988 : Int) * (2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875 : Int) = (480399889266849611725749804426531113511531467743209965466312854757781374484252489747050306158483214591364535811054533280455194016531755976 : Int) * 1 * 2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogH0)) = N3.frac (480399889266849611725749804426531113511531467743209965466312854757781374484252489747050306158483214591364535811054533280455194016531755976) (2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (53334517363468252203470356042138314730546092515023061184890921126357930253858244398763281102257248941409184950392277854289608052631415787558837890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (132106970552014485648611355025089778131863028717649055452921229858513616367030698081963188888459788923383032277081429326722245791879879765667796394036851806640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (277927452593 : Int) * (212411175221826044580011433598782698842172335407905841279724268823790566844203870392845713569895282870729684988127325114683099739916545601 : Int) * (132106970552014485648611355025089778131863028717649055452921229858513616367030698081963188888459788923383032277081429326722245791879879765667796394036851806640625 : Int) = (59034896831687474263903832306923645914966447738216846019678349175635640637153068805434743344560328022029049471855580918658985491183946357298250193393 : Int) * 2476950708145 * 53334517363468252203470356042138314730546092515023061184890921126357930253858244398763281102257248941409184950392277854289608052631415787558837890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogP6) = N3.frac (59034896831687474263903832306923645914966447738216846019678349175635640637153068805434743344560328022029049471855580918658985491183946357298250193393) (132106970552014485648611355025089778131863028717649055452921229858513616367030698081963188888459788923383032277081429326722245791879879765667796394036851806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2476950708145 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (277927452593 : Int) * (277927452593 : Int) * (6135284810580016969341025 : Int) = (77243668904834262423649 : Int) * 2476950708145 * 2476950708145 := by decide +kernel
  have hBridge36 : (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) = N3.frac (77243668904834262423649) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G015082F00LogY ^ 2) = (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogY) := pow_two q11EdgeS005G015082F00LogY
  have hBridge38 : (q11EdgeS005G015082F00LogY ^ 2) = N3.frac (77243668904834262423649) (6135284810580016969341025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6135284810580016969341025 - (77243668904834262423649 : Int) * 1) * (6135284810580016969341025 : Int) = (6058041141675182706917376 : Int) * 1 * 6135284810580016969341025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G015082F00LogY ^ 2)) = N3.frac (6058041141675182706917376) (6135284810580016969341025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (132106970552014485648611355025089778131863028717649055452921229858513616367030698081963188888459788923383032277081429326722245791879879765667796394036851806640625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6135284810580016969341025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (130443734466259602532218805776363775071622066844125149924340088770193283279612684729602594970153787082743924200286196924142697446775156650326774041804800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6058041141675182706917376 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (59034896831687474263903832306923645914966447738216846019678349175635640637153068805434743344560328022029049471855580918658985491183946357298250193393 : Int) * 6135284810580016969341025 * (130443734466259602532218805776363775071622066844125149924340088770193283279612684729602594970153787082743924200286196924142697446775156650326774041804800000000000 : Int) = (59034896831687474263903832306923645914966447738216846019678349175635640637153068805434743344560328022029049471855580918658985491183946357298250193393 : Int) * 132106970552014485648611355025089778131863028717649055452921229858513616367030698081963188888459788923383032277081429326722245791879879765667796394036851806640625 * (6058041141675182706917376 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogP6) / ((1 : Rat) - (q11EdgeS005G015082F00LogY ^ 2))) = N3.frac (59034896831687474263903832306923645914966447738216846019678349175635640637153068805434743344560328022029049471855580918658985491183946357298250193393) (130443734466259602532218805776363775071622066844125149924340088770193283279612684729602594970153787082743924200286196924142697446775156650326774041804800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (130443734466259602532218805776363775071622066844125149924340088770193283279612684729602594970153787082743924200286196924142697446775156650326774041804800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (65221867233129801266109402888181887535811033422062574962170044385096641639806342364801297485076893541371962100143098462071348723387578325163387020902400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (59034896831687474263903832306923645914966447738216846019678349175635640637153068805434743344560328022029049471855580918658985491183946357298250193393 : Int) * (65221867233129801266109402888181887535811033422062574962170044385096641639806342364801297485076893541371962100143098462071348723387578325163387020902400000000000 : Int) = (59034896831687474263903832306923645914966447738216846019678349175635640637153068805434743344560328022029049471855580918658985491183946357298250193393 : Int) * 1 * 130443734466259602532218805776363775071622066844125149924340088770193283279612684729602594970153787082743924200286196924142697446775156650326774041804800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogP6) / ((1 : Rat) - (q11EdgeS005G015082F00LogY ^ 2)))) = N3.frac (59034896831687474263903832306923645914966447738216846019678349175635640637153068805434743344560328022029049471855580918658985491183946357298250193393) (65221867233129801266109402888181887535811033422062574962170044385096641639806342364801297485076893541371962100143098462071348723387578325163387020902400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G015082F00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G015082F00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G015082F00LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G015082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((688719540185 : Int) * 1099511627776 - (1377439080369 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G015082F00LogUp - q11EdgeS005G015082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1377439080369 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1377439080369 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1377439080369 : Int) = (1 : Int) * 1099511627776 * (1377439080369 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G015082F00LogUp - q11EdgeS005G015082F00LogDown) / q11EdgeS005G015082F00LogDown) = N3.frac (1) (1377439080369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (65221867233129801266109402888181887535811033422062574962170044385096641639806342364801297485076893541371962100143098462071348723387578325163387020902400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (195665601699389403798328208664545662607433100266187724886510133155289924919419027094403892455230680624115886300429295386214046170162734975490161062707200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((480399889266849611725749804426531113511531467743209965466312854757781374484252489747050306158483214591364535811054533280455194016531755976 : Int) * 65221867233129801266109402888181887535811033422062574962170044385096641639806342364801297485076893541371962100143098462071348723387578325163387020902400000000000 - (59034896831687474263903832306923645914966447738216846019678349175635640637153068805434743344560328022029049471855580918658985491183946357298250193393 : Int) * 2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875) * (195665601699389403798328208664545662607433100266187724886510133155289924919419027094403892455230680624115886300429295386214046170162734975490161062707200000000000 : Int) = (44095186267016485808481718335461862894103412660800294286783522690151628693483657683334947380223896882342395449533262157612624067203919561194757136942002025574957 : Int) * 2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875 * 65221867233129801266109402888181887535811033422062574962170044385096641639806342364801297485076893541371962100143098462071348723387578325163387020902400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogP6) / ((1 : Rat) - (q11EdgeS005G015082F00LogY ^ 2))))) = N3.frac (44095186267016485808481718335461862894103412660800294286783522690151628693483657683334947380223896882342395449533262157612624067203919561194757136942002025574957) (195665601699389403798328208664545662607433100266187724886510133155289924919419027094403892455230680624115886300429295386214046170162734975490161062707200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G015082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (195665601699389403798328208664545662607433100266187724886510133155289924919419027094403892455230680624115886300429295386214046170162734975490161062707200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1910796891595599646468048912739703736400713869786989500844825519094628173041201436468788012258112115469881702152629837755996544630495458745021104128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((44095186267016485808481718335461862894103412660800294286783522690151628693483657683334947380223896882342395449533262157612624067203919561194757136942002025574957 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 195665601699389403798328208664545662607433100266187724886510133155289924919419027094403892455230680624115886300429295386214046170162734975490161062707200000000000) * (1910796891595599646468048912739703736400713869786989500844825519094628173041201436468788012258112115469881702152629837755996544630495458745021104128000000000000000000000 : Int) = (1755080531421030221279319195464543933395170649955175580812128048854975878444681358120228370457455209340256809707602906938603264369208340327015897113252998230153375426501 : Int) * 195665601699389403798328208664545662607433100266187724886510133155289924919419027094403892455230680624115886300429295386214046170162734975490161062707200000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogP6) / ((1 : Rat) - (q11EdgeS005G015082F00LogY ^ 2))))) + ((q11EdgeS005G015082F00LogK : Rat) * L2.lo)) = N3.frac (1755080531421030221279319195464543933395170649955175580812128048854975878444681358120228370457455209340256809707602906938603264369208340327015897113252998230153375426501) (1910796891595599646468048912739703736400713869786989500844825519094628173041201436468788012258112115469881702152629837755996544630495458745021104128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (65221867233129801266109402888181887535811033422062574962170044385096641639806342364801297485076893541371962100143098462071348723387578325163387020902400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (39133120339877880759665641732909132521486620053237544977302026631057984983883805418880778491046136124823177260085859077242809234032546995098032212541440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((480399889266849611725749804426531113511531467743209965466312854757781374484252489747050306158483214591364535811054533280455194016531755976 : Int) * 65221867233129801266109402888181887535811033422062574962170044385096641639806342364801297485076893541371962100143098462071348723387578325163387020902400000000000 + (59034896831687474263903832306923645914966447738216846019678349175635640637153068805434743344560328022029049471855580918658985491183946357298250193393 : Int) * 2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875) * (39133120339877880759665641732909132521486620053237544977302026631057984983883805418880778491046136124823177260085859077242809234032546995098032212541440000000000 : Int) = (8819037253474139037894368636209057177588990907258018594642564753253939757707494305431573158611301068481951483533087290888751510543174694828372163017158305347063 : Int) * 2131700562962620080735972940671444755261033506797759496963928304563445309776534570247074660977727385343567700586643321684384490208544921875 * 65221867233129801266109402888181887535811033422062574962170044385096641639806342364801297485076893541371962100143098462071348723387578325163387020902400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogP6) / ((1 : Rat) - (q11EdgeS005G015082F00LogY ^ 2))))) = N3.frac (8819037253474139037894368636209057177588990907258018594642564753253939757707494305431573158611301068481951483533087290888751510543174694828372163017158305347063) (39133120339877880759665641732909132521486620053237544977302026631057984983883805418880778491046136124823177260085859077242809234032546995098032212541440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (39133120339877880759665641732909132521486620053237544977302026631057984983883805418880778491046136124823177260085859077242809234032546995098032212541440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1377439080369 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (39133120339877880759665641732909132521486620053237544977302026631057984983883805418880778491046136124823177260085859077242809234032546995098032212541440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((8819037253474139037894368636209057177588990907258018594642564753253939757707494305431573158611301068481951483533087290888751510543174694828372163017158305347063 : Int) * 1377439080369 + (1 : Int) * 39133120339877880759665641732909132521486620053237544977302026631057984983883805418880778491046136124823177260085859077242809234032546995098032212541440000000000) * (39133120339877880759665641732909132521486620053237544977302026631057984983883805418880778491046136124823177260085859077242809234032546995098032212541440000000000 : Int) = (8819037253502549093117569193566776864232345449042972738773998475747716384860293258663320432455430737318240263959030060918851844952254903179279377086918305347063 : Int) * 39133120339877880759665641732909132521486620053237544977302026631057984983883805418880778491046136124823177260085859077242809234032546995098032212541440000000000 * 1377439080369 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogP6) / ((1 : Rat) - (q11EdgeS005G015082F00LogY ^ 2))))) + ((q11EdgeS005G015082F00LogUp - q11EdgeS005G015082F00LogDown) / q11EdgeS005G015082F00LogDown)) = N3.frac (8819037253502549093117569193566776864232345449042972738773998475747716384860293258663320432455430737318240263959030060918851844952254903179279377086918305347063) (39133120339877880759665641732909132521486620053237544977302026631057984983883805418880778491046136124823177260085859077242809234032546995098032212541440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G015082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (39133120339877880759665641732909132521486620053237544977302026631057984983883805418880778491046136124823177260085859077242809234032546995098032212541440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1910796891595599646468048912739703736400713869786989500844825519094628173041201436468788012258112115469881702152629837755996544630495458745021104128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((8819037253502549093117569193566776864232345449042972738773998475747716384860293258663320432455430737318240263959030060918851844952254903179279377086918305347063 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 39133120339877880759665641732909132521486620053237544977302026631057984983883805418880778491046136124823177260085859077242809234032546995098032212541440000000000) * (1910796891595599646468048912739703736400713869786989500844825519094628173041201436468788012258112115469881702152629837755996544630495458745021104128000000000000000000000 : Int) = (1755080531425876506995157020016022554790255052231338813914607568277369833090231345846175096111485246755717842546637270489440676906882014644280094326756438036167517624379 : Int) * 39133120339877880759665641732909132521486620053237544977302026631057984983883805418880778491046136124823177260085859077242809234032546995098032212541440000000000 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogP6) / ((1 : Rat) - (q11EdgeS005G015082F00LogY ^ 2))))) + ((q11EdgeS005G015082F00LogUp - q11EdgeS005G015082F00LogDown) / q11EdgeS005G015082F00LogDown)) + ((q11EdgeS005G015082F00LogK : Rat) * L2.hi)) = N3.frac (1755080531425876506995157020016022554790255052231338813914607568277369833090231345846175096111485246755717842546637270489440676906882014644280094326756438036167517624379) (1910796891595599646468048912739703736400713869786989500844825519094628173041201436468788012258112115469881702152629837755996544630495458745021104128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1910796891595599646468048912739703736400713869786989500844825519094628173041201436468788012258112115469881702152629837755996544630495458745021104128000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1009909248056 : Int) * 1910796891595599646468048912739703736400713869786989500844825519094628173041201436468788012258112115469881702152629837755996544630495458745021104128000000000000000000000 ≤ (1755080531421030221279319195464543933395170649955175580812128048854975878444681358120228370457455209340256809707602906938603264369208340327015897113252998230153375426501 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1755080531421030221279319195464543933395170649955175580812128048854975878444681358120228370457455209340256809707602906938603264369208340327015897113252998230153375426501 : Int) * 1099511627776 < ((1009909248056 : Int)+1) * 1910796891595599646468048912739703736400713869786989500844825519094628173041201436468788012258112115469881702152629837755996544630495458745021104128000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogP6) / ((1 : Rat) - (q11EdgeS005G015082F00LogY ^ 2))))) + ((q11EdgeS005G015082F00LogK : Rat) * L2.lo))) = N3.frac (1009909248056) 1099511627776 := root129_rdn_cert (1009909248056 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1910796891595599646468048912739703736400713869786989500844825519094628173041201436468788012258112115469881702152629837755996544630495458745021104128000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1009909248060 : Int)-1) * 1910796891595599646468048912739703736400713869786989500844825519094628173041201436468788012258112115469881702152629837755996544630495458745021104128000000000000000000000 < (1755080531425876506995157020016022554790255052231338813914607568277369833090231345846175096111485246755717842546637270489440676906882014644280094326756438036167517624379 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1755080531425876506995157020016022554790255052231338813914607568277369833090231345846175096111485246755717842546637270489440676906882014644280094326756438036167517624379 : Int) * 1099511627776 ≤ (1009909248060 : Int) * 1910796891595599646468048912739703736400713869786989500844825519094628173041201436468788012258112115469881702152629837755996544630495458745021104128000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogP6) / ((1 : Rat) - (q11EdgeS005G015082F00LogY ^ 2))))) + ((q11EdgeS005G015082F00LogUp - q11EdgeS005G015082F00LogDown) / q11EdgeS005G015082F00LogDown)) + ((q11EdgeS005G015082F00LogK : Rat) * L2.hi))) = N3.frac (1009909248060) 1099511627776 := root129_rup_cert (1009909248060 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G015082F00LogPositive.lo = N3.frac (126238656007) (137438953472) := by simp only [q11EdgeS005G015082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G015082F00LogPositive.hi = N3.frac (252477312015) (274877906944) := by simp only [q11EdgeS005G015082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1009909248056 : Int) * 137438953472 = (126238656007 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogP6) / ((1 : Rat) - (q11EdgeS005G015082F00LogY ^ 2))))) + ((q11EdgeS005G015082F00LogK : Rat) * L2.lo))) = q11EdgeS005G015082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1009909248060 : Int) * 274877906944 = (252477312015 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G015082F00LogY * q11EdgeS005G015082F00LogP6) / ((1 : Rat) - (q11EdgeS005G015082F00LogY ^ 2))))) + ((q11EdgeS005G015082F00LogUp - q11EdgeS005G015082F00LogDown) / q11EdgeS005G015082F00LogDown)) + ((q11EdgeS005G015082F00LogK : Rat) * L2.hi))) = q11EdgeS005G015082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G015082F00LogValue : QI := ⟨((126238656007 : Rat) / 137438953472), ((252477312015 : Rat) / 274877906944)⟩
theorem q11EdgeS005G015082F00LogValue_exact : logI q11EdgeS005G015082F00LogArgument = q11EdgeS005G015082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082F00LogArgument q11EdgeS005G015082F00LogK q11EdgeS005G015082F00LogPositive q11EdgeS005G015082F00LogValue q11EdgeS005G015082F00LogK_exact q11EdgeS005G015082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F00LogArgument = N3.frac (382190772457209294047853289557720841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (152537852429968186100652546025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 152537852429968186100652546025000000 < (382190772457209294047853289557720841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082F00LogPositive.lo = N3.frac (126238656007) (137438953472) := by simp only [q11EdgeS005G015082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082F00LogPositive.hi = N3.frac (252477312015) (274877906944) := by simp only [q11EdgeS005G015082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082F00LogValue.lo = N3.frac (126238656007) (137438953472) := by simp only [q11EdgeS005G015082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082F00LogValue.hi = N3.frac (252477312015) (274877906944) := by simp only [q11EdgeS005G015082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (126238656007 : Int) * 137438953472 = (126238656007 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082F00LogPositive.lo = q11EdgeS005G015082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (252477312015 : Int) * 274877906944 = (252477312015 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082F00LogPositive.hi = q11EdgeS005G015082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082F00AtanMagnitude : Rat := ((456193218861340029 : Rat) / 417227179750000000)
def q11EdgeS005G015082F00AtanReduced : Rat := ((417227179750000000 : Rat) / 456193218861340029)
def q11EdgeS005G015082F00AtanRatio : Rat := ((300329062415979913 : Rat) / 3076454414695360116)
def q11EdgeS005G015082F00AtanDown : Rat := ((13417040031 : Rat) / 137438953472)
def q11EdgeS005G015082F00AtanUp : Rat := ((107336320249 : Rat) / 1099511627776)
def q11EdgeS005G015082F00AtanIndex : Nat := 3
theorem q11EdgeS005G015082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082F00AtanArgument = q11EdgeS005G015082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082F00AtanArgument = N3.frac (456193218861340029) (417227179750000000) := by simp only [q11EdgeS005G015082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 417227179750000000 ≤ (456193218861340029 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G015082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082F00AtanMagnitude = N3.frac (456193218861340029) (417227179750000000) := by simp only [q11EdgeS005G015082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (456193218861340029 : Int) * 417227179750000000 = (456193218861340029 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082F00AtanArgument = q11EdgeS005G015082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082F00AtanMagnitude = q11EdgeS005G015082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G015082F00AtanMagnitude = N3.frac (456193218861340029) (417227179750000000) := by simp only [q11EdgeS005G015082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 417227179750000000 < (456193218861340029 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G015082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (456193218861340029 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (456193218861340029 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 417227179750000000 * (456193218861340029 : Int) = (417227179750000000 : Int) * 1 * (456193218861340029 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G015082F00AtanMagnitude) = N3.frac (417227179750000000) (456193218861340029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G015082F00AtanReduced = N3.frac (417227179750000000) (456193218861340029) := by simp only [q11EdgeS005G015082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (456193218861340029 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (456193218861340029 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (417227179750000000 : Int) * 456193218861340029 = (417227179750000000 : Int) * 456193218861340029 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G015082F00AtanMagnitude) = q11EdgeS005G015082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G015082F00AtanIndex_exact : atIdx q11EdgeS005G015082F00AtanReduced = q11EdgeS005G015082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G015082F00AtanReduced = N3.frac (417227179750000000) (456193218861340029) := by simp only [q11EdgeS005G015082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (456193218861340029 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 456193218861340029 ≤ (417227179750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (456193218861340029 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 456193218861340029 ≤ (417227179750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (456193218861340029 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 456193218861340029 ≤ (417227179750000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G015082F00AtanIndex]
theorem q11EdgeS005G015082F00AtanRatio_exact : (q11EdgeS005G015082F00AtanReduced - (q11EdgeS005G015082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082F00AtanReduced * ((q11EdgeS005G015082F00AtanIndex : Rat) / 4)) = q11EdgeS005G015082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G015082F00AtanReduced = N3.frac (417227179750000000) (456193218861340029) := by simp only [q11EdgeS005G015082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G015082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G015082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G015082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (456193218861340029 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1824772875445360116 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((417227179750000000 : Int) * 4 - (3 : Int) * 456193218861340029) * (1824772875445360116 : Int) = (300329062415979913 : Int) * 456193218861340029 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082F00AtanReduced - ((q11EdgeS005G015082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (300329062415979913) (1824772875445360116) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (456193218861340029 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (152064406287113343 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (417227179750000000 : Int) * (3 : Int) * (152064406287113343 : Int) = (104306794937500000 : Int) * 456193218861340029 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F00AtanReduced * ((q11EdgeS005G015082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (104306794937500000) (152064406287113343) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152064406287113343 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (152064406287113343 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 152064406287113343 + (104306794937500000 : Int) * 1) * (152064406287113343 : Int) = (256371201224613343 : Int) * 1 * 152064406287113343 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082F00AtanReduced * ((q11EdgeS005G015082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (256371201224613343) (152064406287113343) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1824772875445360116 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (152064406287113343 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3076454414695360116 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (256371201224613343 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (300329062415979913 : Int) * 152064406287113343 * (3076454414695360116 : Int) = (300329062415979913 : Int) * 1824772875445360116 * (256371201224613343 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082F00AtanReduced - ((q11EdgeS005G015082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082F00AtanReduced * ((q11EdgeS005G015082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (300329062415979913) (3076454414695360116) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082F00AtanRatio = N3.frac (300329062415979913) (3076454414695360116) := by simp only [q11EdgeS005G015082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3076454414695360116 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3076454414695360116 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (300329062415979913 : Int) * 3076454414695360116 = (300329062415979913 : Int) * 3076454414695360116 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082F00AtanReduced - ((q11EdgeS005G015082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082F00AtanReduced * ((q11EdgeS005G015082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082F00AtanDown_exact : rdn q11EdgeS005G015082F00AtanRatio = q11EdgeS005G015082F00AtanDown := by
  have hBridge1 : q11EdgeS005G015082F00AtanRatio = N3.frac (300329062415979913) (3076454414695360116) := by simp only [q11EdgeS005G015082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3076454414695360116 : Nat) := by decide +kernel
  have hInt3 : (107336320248 : Int) * 3076454414695360116 ≤ (300329062415979913 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (300329062415979913 : Int) * 1099511627776 < ((107336320248 : Int)+1) * 3076454414695360116 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082F00AtanRatio) = N3.frac (107336320248) 1099511627776 := root129_rdn_cert (107336320248 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (107336320248 : Int) * 137438953472 = (13417040031 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082F00AtanRatio) = q11EdgeS005G015082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082F00AtanUp_exact : rup q11EdgeS005G015082F00AtanRatio = q11EdgeS005G015082F00AtanUp := by
  have hBridge1 : q11EdgeS005G015082F00AtanRatio = N3.frac (300329062415979913) (3076454414695360116) := by simp only [q11EdgeS005G015082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3076454414695360116 : Nat) := by decide +kernel
  have hInt3 : ((107336320249 : Int)-1) * 3076454414695360116 < (300329062415979913 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (300329062415979913 : Int) * 1099511627776 ≤ (107336320249 : Int) * 3076454414695360116 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082F00AtanRatio) = N3.frac (107336320249) 1099511627776 := root129_rup_cert (107336320249 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082F00AtanUp = N3.frac (107336320249) (1099511627776) := by simp only [q11EdgeS005G015082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (107336320249 : Int) * 1099511627776 = (107336320249 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082F00AtanRatio) = q11EdgeS005G015082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082F00AtanH0 : Rat := ((922964884431720417794776125118988725030571895419206424214852230651591468302527940612596023061336516400916512575133 : Rat) / (385 * 2 ^ 370))
def q11EdgeS005G015082F00AtanH1 : Rat := ((48737796969045296101873028743629603530586125051881870466286755902651136772695095434456998761 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS005G015082F00AtanH2 : Rat := ((515472183963224704057520078014449842801759036849056542552744592506653 : Rat) / (385 * 2 ^ 222))
def q11EdgeS005G015082F00AtanH3 : Rat := ((3896065478736597066432992991995353083548038791 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G015082F00AtanH4 : Rat := ((206163972577523281073975 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G015082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082F00AtanP1 : Rat := ((180016963193456480961 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G015082F00AtanP2 : Rat := ((32406107037394265387958492911813755483521 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G015082F00AtanP3 : Rat := ((5833648977793814517856096481117912546420598206398689685743681 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G015082F00AtanP4 : Rat := ((1050155773319054132095489949623026784943399154291818770021400709626222496502557441 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G015082F00AtanP5 : Rat := ((189045853192971995259612754212419807166378773000977370680526740073664982927025714082868575672625380801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G015082F00AtanP6 : Rat := ((34031460396114817029668072429332727604664907398124188760011786533800727410482385179218871429551597474390967112814031429761 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G015082F00AtanH6_exact : hsum (-q11EdgeS005G015082F00AtanDown ^ 2) 6 0 = q11EdgeS005G015082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge8 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (-180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082F00AtanH5_exact : hsum (-q11EdgeS005G015082F00AtanDown ^ 2) 5 1 = q11EdgeS005G015082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge8 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (-180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-180016963193456480961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH6)) = q11EdgeS005G015082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F00AtanDown ^ 2) 5 0 q11EdgeS005G015082F00AtanH6 q11EdgeS005G015082F00AtanH5 q11EdgeS005G015082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a121f14e95c3aff4 : q11EdgeS005G015082F00AtanH4 = N3.frac (206163972577523281073975) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanH4_exact : hsum (-q11EdgeS005G015082F00AtanDown ^ 2) 4 2 = q11EdgeS005G015082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge8 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (-180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F00AtanH4 = N3.frac (206163972577523281073975) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a121f14e95c3aff4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-180016963193456480961 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-180016963193456480961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH5) = N3.frac (-180016963193456480961) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-180016963193456480961 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206163972577523281073975 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH5)) = N3.frac (206163972577523281073975) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206163972577523281073975 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206163972577523281073975 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH5)) = q11EdgeS005G015082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F00AtanDown ^ 2) 4 1 q11EdgeS005G015082F00AtanH5 q11EdgeS005G015082F00AtanH4 q11EdgeS005G015082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8549af46bdd276b0 : q11EdgeS005G015082F00AtanH3 = N3.frac (3896065478736597066432992991995353083548038791) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanH3_exact : hsum (-q11EdgeS005G015082F00AtanDown ^ 2) 3 3 = q11EdgeS005G015082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge8 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (-180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F00AtanH3 = N3.frac (3896065478736597066432992991995353083548038791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8549af46bdd276b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F00AtanH4 = N3.frac (206163972577523281073975) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a121f14e95c3aff4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-180016963193456480961 : Int) * (206163972577523281073975 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-4123668029256086639613346284394077357787775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH4) = N3.frac (-4123668029256086639613346284394077357787775) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-4123668029256086639613346284394077357787775 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3896065478736597066432992991995353083548038791 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH4)) = N3.frac (3896065478736597066432992991995353083548038791) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3896065478736597066432992991995353083548038791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3896065478736597066432992991995353083548038791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH4)) = q11EdgeS005G015082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F00AtanDown ^ 2) 3 2 q11EdgeS005G015082F00AtanH4 q11EdgeS005G015082F00AtanH3 q11EdgeS005G015082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1ec6f594f3cb5dac : q11EdgeS005G015082F00AtanH2 = N3.frac (515472183963224704057520078014449842801759036849056542552744592506653) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanH2_exact : hsum (-q11EdgeS005G015082F00AtanDown ^ 2) 2 4 = q11EdgeS005G015082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge8 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (-180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F00AtanH2 = N3.frac (515472183963224704057520078014449842801759036849056542552744592506653) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1ec6f594f3cb5dac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F00AtanH3 = N3.frac (3896065478736597066432992991995353083548038791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8549af46bdd276b0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-180016963193456480961 : Int) * (3896065478736597066432992991995353083548038791 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-701357875885022397963992482135609533151198656969895541699980958151 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH3) = N3.frac (-701357875885022397963992482135609533151198656969895541699980958151) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-701357875885022397963992482135609533151198656969895541699980958151 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (515472183963224704057520078014449842801759036849056542552744592506653 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH3)) = N3.frac (515472183963224704057520078014449842801759036849056542552744592506653) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (515472183963224704057520078014449842801759036849056542552744592506653 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (515472183963224704057520078014449842801759036849056542552744592506653 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH3)) = q11EdgeS005G015082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F00AtanDown ^ 2) 2 3 q11EdgeS005G015082F00AtanH3 q11EdgeS005G015082F00AtanH2 q11EdgeS005G015082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d241f6f67dcb4445 : q11EdgeS005G015082F00AtanH1 = N3.frac (48737796969045296101873028743629603530586125051881870466286755902651136772695095434456998761) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanH1_exact : hsum (-q11EdgeS005G015082F00AtanDown ^ 2) 1 5 = q11EdgeS005G015082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge8 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (-180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F00AtanH1 = N3.frac (48737796969045296101873028743629603530586125051881870466286755902651136772695095434456998761) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d241f6f67dcb4445
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F00AtanH2 = N3.frac (515472183963224704057520078014449842801759036849056542552744592506653) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1ec6f594f3cb5dac
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-180016963193456480961 : Int) * (515472183963224704057520078014449842801759036849056542552744592506653 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-92793737167758449653815211240352823238277723568240188215124553312887750953398019360333533 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH2) = N3.frac (-92793737167758449653815211240352823238277723568240188215124553312887750953398019360333533) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-92793737167758449653815211240352823238277723568240188215124553312887750953398019360333533 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48737796969045296101873028743629603530586125051881870466286755902651136772695095434456998761 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH2)) = N3.frac (48737796969045296101873028743629603530586125051881870466286755902651136772695095434456998761) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48737796969045296101873028743629603530586125051881870466286755902651136772695095434456998761 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48737796969045296101873028743629603530586125051881870466286755902651136772695095434456998761 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH2)) = q11EdgeS005G015082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F00AtanDown ^ 2) 1 4 q11EdgeS005G015082F00AtanH2 q11EdgeS005G015082F00AtanH1 q11EdgeS005G015082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1a136871c637a2f8 : q11EdgeS005G015082F00AtanH0 = N3.frac (922964884431720417794776125118988725030571895419206424214852230651591468302527940612596023061336516400916512575133) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanH0_exact : hsum (-q11EdgeS005G015082F00AtanDown ^ 2) 0 6 = q11EdgeS005G015082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge8 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (-180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F00AtanH0 = N3.frac (922964884431720417794776125118988725030571895419206424214852230651591468302527940612596023061336516400916512575133) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1a136871c637a2f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F00AtanH1 = N3.frac (48737796969045296101873028743629603530586125051881870466286755902651136772695095434456998761) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d241f6f67dcb4445
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-180016963193456480961 : Int) * (48737796969045296101873028743629603530586125051881870466286755902651136772695095434456998761 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-2924543401035593968372705359239504642017192662409601612790161965266617758655292138532670061874697082393532363107 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH1) = N3.frac (-2924543401035593968372705359239504642017192662409601612790161965266617758655292138532670061874697082393532363107) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-2924543401035593968372705359239504642017192662409601612790161965266617758655292138532670061874697082393532363107 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (922964884431720417794776125118988725030571895419206424214852230651591468302527940612596023061336516400916512575133 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH1)) = N3.frac (922964884431720417794776125118988725030571895419206424214852230651591468302527940612596023061336516400916512575133) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (922964884431720417794776125118988725030571895419206424214852230651591468302527940612596023061336516400916512575133 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (922964884431720417794776125118988725030571895419206424214852230651591468302527940612596023061336516400916512575133 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082F00AtanDown ^ 2)) * q11EdgeS005G015082F00AtanH1)) = q11EdgeS005G015082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F00AtanDown ^ 2) 0 5 q11EdgeS005G015082F00AtanH1 q11EdgeS005G015082F00AtanH0 q11EdgeS005G015082F00AtanH1_exact hBridge33
theorem q11EdgeS005G015082F00AtanP0_exact : (q11EdgeS005G015082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G015082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0fd1c8c3a740fa32 : q11EdgeS005G015082F00AtanP1 = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanP1_exact : (q11EdgeS005G015082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G015082F00AtanP1 = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0fd1c8c3a740fa32
  have hBridge2 : q11EdgeS005G015082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge10 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (180016963193456480961 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F00AtanP0 * (q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180016963193456480961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (180016963193456480961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F00AtanP0 * (q11EdgeS005G015082F00AtanDown ^ 2)) = q11EdgeS005G015082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F00AtanDown ^ 2) 0 q11EdgeS005G015082F00AtanP0 q11EdgeS005G015082F00AtanP1 q11EdgeS005G015082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_17852e3239ec6bf0 : q11EdgeS005G015082F00AtanP2 = N3.frac (32406107037394265387958492911813755483521) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanP2_exact : (q11EdgeS005G015082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G015082F00AtanP2 = N3.frac (32406107037394265387958492911813755483521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_17852e3239ec6bf0
  have hBridge2 : q11EdgeS005G015082F00AtanP1 = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0fd1c8c3a740fa32
  have hBridge3 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge10 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180016963193456480961 : Int) * (180016963193456480961 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (32406107037394265387958492911813755483521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F00AtanP1 * (q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (32406107037394265387958492911813755483521) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32406107037394265387958492911813755483521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (32406107037394265387958492911813755483521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F00AtanP1 * (q11EdgeS005G015082F00AtanDown ^ 2)) = q11EdgeS005G015082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F00AtanDown ^ 2) 1 q11EdgeS005G015082F00AtanP1 q11EdgeS005G015082F00AtanP2 q11EdgeS005G015082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6c42e7cc0e451151 : q11EdgeS005G015082F00AtanP3 = N3.frac (5833648977793814517856096481117912546420598206398689685743681) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanP3_exact : (q11EdgeS005G015082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G015082F00AtanP3 = N3.frac (5833648977793814517856096481117912546420598206398689685743681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6c42e7cc0e451151
  have hBridge2 : q11EdgeS005G015082F00AtanP2 = N3.frac (32406107037394265387958492911813755483521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_17852e3239ec6bf0
  have hBridge3 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge10 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32406107037394265387958492911813755483521 : Int) * (180016963193456480961 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5833648977793814517856096481117912546420598206398689685743681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F00AtanP2 * (q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (5833648977793814517856096481117912546420598206398689685743681) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5833648977793814517856096481117912546420598206398689685743681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5833648977793814517856096481117912546420598206398689685743681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F00AtanP2 * (q11EdgeS005G015082F00AtanDown ^ 2)) = q11EdgeS005G015082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F00AtanDown ^ 2) 2 q11EdgeS005G015082F00AtanP2 q11EdgeS005G015082F00AtanP3 q11EdgeS005G015082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_462605d9e79ba13c : q11EdgeS005G015082F00AtanP4 = N3.frac (1050155773319054132095489949623026784943399154291818770021400709626222496502557441) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanP4_exact : (q11EdgeS005G015082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G015082F00AtanP4 = N3.frac (1050155773319054132095489949623026784943399154291818770021400709626222496502557441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_462605d9e79ba13c
  have hBridge2 : q11EdgeS005G015082F00AtanP3 = N3.frac (5833648977793814517856096481117912546420598206398689685743681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6c42e7cc0e451151
  have hBridge3 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge10 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5833648977793814517856096481117912546420598206398689685743681 : Int) * (180016963193456480961 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1050155773319054132095489949623026784943399154291818770021400709626222496502557441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F00AtanP3 * (q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (1050155773319054132095489949623026784943399154291818770021400709626222496502557441) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1050155773319054132095489949623026784943399154291818770021400709626222496502557441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1050155773319054132095489949623026784943399154291818770021400709626222496502557441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F00AtanP3 * (q11EdgeS005G015082F00AtanDown ^ 2)) = q11EdgeS005G015082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F00AtanDown ^ 2) 3 q11EdgeS005G015082F00AtanP3 q11EdgeS005G015082F00AtanP4 q11EdgeS005G015082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6b363b7ec1ca828c : q11EdgeS005G015082F00AtanP5 = N3.frac (189045853192971995259612754212419807166378773000977370680526740073664982927025714082868575672625380801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanP5_exact : (q11EdgeS005G015082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G015082F00AtanP5 = N3.frac (189045853192971995259612754212419807166378773000977370680526740073664982927025714082868575672625380801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6b363b7ec1ca828c
  have hBridge2 : q11EdgeS005G015082F00AtanP4 = N3.frac (1050155773319054132095489949623026784943399154291818770021400709626222496502557441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_462605d9e79ba13c
  have hBridge3 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge10 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1050155773319054132095489949623026784943399154291818770021400709626222496502557441 : Int) * (180016963193456480961 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (189045853192971995259612754212419807166378773000977370680526740073664982927025714082868575672625380801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F00AtanP4 * (q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (189045853192971995259612754212419807166378773000977370680526740073664982927025714082868575672625380801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189045853192971995259612754212419807166378773000977370680526740073664982927025714082868575672625380801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (189045853192971995259612754212419807166378773000977370680526740073664982927025714082868575672625380801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F00AtanP4 * (q11EdgeS005G015082F00AtanDown ^ 2)) = q11EdgeS005G015082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F00AtanDown ^ 2) 4 q11EdgeS005G015082F00AtanP4 q11EdgeS005G015082F00AtanP5 q11EdgeS005G015082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0df17845cd879396 : q11EdgeS005G015082F00AtanP6 = N3.frac (34031460396114817029668072429332727604664907398124188760011786533800727410482385179218871429551597474390967112814031429761) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanP6_exact : (q11EdgeS005G015082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G015082F00AtanP6 = N3.frac (34031460396114817029668072429332727604664907398124188760011786533800727410482385179218871429551597474390967112814031429761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0df17845cd879396
  have hBridge2 : q11EdgeS005G015082F00AtanP5 = N3.frac (189045853192971995259612754212419807166378773000977370680526740073664982927025714082868575672625380801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6b363b7ec1ca828c
  have hBridge3 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13417040031 : Int) * (13417040031 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (180016963193456480961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F00AtanDown ^ 2) = (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanDown) := pow_two q11EdgeS005G015082F00AtanDown
  have hBridge10 : (q11EdgeS005G015082F00AtanDown ^ 2) = N3.frac (180016963193456480961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189045853192971995259612754212419807166378773000977370680526740073664982927025714082868575672625380801 : Int) * (180016963193456480961 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (34031460396114817029668072429332727604664907398124188760011786533800727410482385179218871429551597474390967112814031429761 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F00AtanP5 * (q11EdgeS005G015082F00AtanDown ^ 2)) = N3.frac (34031460396114817029668072429332727604664907398124188760011786533800727410482385179218871429551597474390967112814031429761) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34031460396114817029668072429332727604664907398124188760011786533800727410482385179218871429551597474390967112814031429761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (34031460396114817029668072429332727604664907398124188760011786533800727410482385179218871429551597474390967112814031429761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F00AtanP5 * (q11EdgeS005G015082F00AtanDown ^ 2)) = q11EdgeS005G015082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F00AtanDown ^ 2) 5 q11EdgeS005G015082F00AtanP5 q11EdgeS005G015082F00AtanP6 q11EdgeS005G015082F00AtanP5_exact hBridge19
def q11EdgeS005G015082F00AtanSeries : QI := ⟨((3040919509787500621199617204643104359761176504038368803028717110482665125712101419036331649692041287124183438722191795986032783898903784046676810081 : Rat) / (5005 * 2 ^ 481)), ((3040919509816272734134247154934408062690716069099846567805991506601215490690306624893020573749197408725214655095553103891662822618626736654527882911 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS005G015082F00AtanShifted : QI := ⟨((2207707837232991568333022264271237376638128706258458756616032715279035778178906547262777487834927296179160284298645818864436732710601654014503288001102385004671377 : Rat) / (477313995361328125 * 2 ^ 481)), ((2207707837235735490849452036961053544962186223627891907813258082207768337974124573140018517112990305008127901377906345763482667988564170122351885247897054702997103 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G015082F00AtanPositive : QI := ⟨((2473435720474595242388693501468738841951102830018210024991212060429761732576097316165756794517781757814677575698309616083141619523670888643299519883519579930751377 : Rat) / (477313995361328125 * 2 ^ 481)), ((2473435720477339164920023816889202613422728949124775055384863565000437442519754826241496535909027718502835305888906638682694655660572232406550984560309631812111983 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G015082F00AtanValue : QI := ⟨((456287295097 : Rat) / 549755813888), ((228143647549 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6b381621182bc544 : q11EdgeS005G015082F00AtanSeries.lo = N3.frac (3040919509787500621199617204643104359761176504038368803028717110482665125712101419036331649692041287124183438722191795986032783898903784046676810081) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7aeb0c92b6ef5afa : q11EdgeS005G015082F00AtanSeries.hi = N3.frac (3040919509816272734134247154934408062690716069099846567805991506601215490690306624893020573749197408725214655095553103891662822618626736654527882911) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanSeries_exact : atser q11EdgeS005G015082F00AtanRatio = q11EdgeS005G015082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082F00AtanRatio q11EdgeS005G015082F00AtanDown q11EdgeS005G015082F00AtanUp q11EdgeS005G015082F00AtanH0 q11EdgeS005G015082F00AtanP6 q11EdgeS005G015082F00AtanSeries
    q11EdgeS005G015082F00AtanDown_exact q11EdgeS005G015082F00AtanUp_exact q11EdgeS005G015082F00AtanH0_exact q11EdgeS005G015082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F00AtanDown = N3.frac (13417040031) (137438953472) := by simp only [q11EdgeS005G015082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082F00AtanUp = N3.frac (107336320249) (1099511627776) := by simp only [q11EdgeS005G015082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082F00AtanH0 = N3.frac (922964884431720417794776125118988725030571895419206424214852230651591468302527940612596023061336516400916512575133) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1a136871c637a2f8
  have hBridge7 : q11EdgeS005G015082F00AtanP6 = N3.frac (34031460396114817029668072429332727604664907398124188760011786533800727410482385179218871429551597474390967112814031429761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0df17845cd879396
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (13417040031 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G015082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (13417040031 : Int) * (922964884431720417794776125118988725030571895419206424214852230651591468302527940612596023061336516400916512575133 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (12383456801627681531752556013404536361972834819663038119943040123402047944073084997695191504245351208913184894309474356149123 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanH0) = N3.frac (12383456801627681531752556013404536361972834819663038119943040123402047944073084997695191504245351208913184894309474356149123) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13417040031 : Int) * (34031460396114817029668072429332727604664907398124188760011786533800727410482385179218871429551597474390967112814031429761 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (456601466448063616959297042426964624890207804901540294902478391955831094243361130969940707280935979693902103097430352751595501762591 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanP6) = N3.frac (456601466448063616959297042426964624890207804901540294902478391955831094243361130969940707280935979693902103097430352751595501762591) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (456601466448063616959297042426964624890207804901540294902478391955831094243361130969940707280935979693902103097430352751595501762591 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (456601466448063616959297042426964624890207804901540294902478391955831094243361130969940707280935979693902103097430352751595501762591 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanP6) / (13 : Rat)) = N3.frac (456601466448063616959297042426964624890207804901540294902478391955831094243361130969940707280935979693902103097430352751595501762591) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((12383456801627681531752556013404536361972834819663038119943040123402047944073084997695191504245351208913184894309474356149123 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (456601466448063616959297042426964624890207804901540294902478391955831094243361130969940707280935979693902103097430352751595501762591 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3040919509787500621199617204643104359761176504038368803028717110482665125712101419036331649692041287124183438722191795986032783898903784046676810081 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanH0) - ((q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanP6) / (13 : Rat))) = N3.frac (3040919509787500621199617204643104359761176504038368803028717110482665125712101419036331649692041287124183438722191795986032783898903784046676810081) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((12383456801627681531752556013404536361972834819663038119943040123402047944073084997695191504245351208913184894309474356149123 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (456601466448063616959297042426964624890207804901540294902478391955831094243361130969940707280935979693902103097430352751595501762591 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3040919509787852204328782213628163018483845266799534263038491296509740034073907408978899037762888141468789759426556100605417805270522512583034005151 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanH0) + ((q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanP6) / (13 : Rat))) = N3.frac (3040919509787852204328782213628163018483845266799534263038491296509740034073907408978899037762888141468789759426556100605417805270522512583034005151) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((107336320249 : Int) * 137438953472 - (13417040031 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G015082F00AtanUp - q11EdgeS005G015082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3040919509787852204328782213628163018483845266799534263038491296509740034073907408978899037762888141468789759426556100605417805270522512583034005151 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3040919509816272734134247154934408062690716069099846567805991506601215490690306624893020573749197408725214655095553103891662822618626736654527882911 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanH0) + ((q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G015082F00AtanUp - q11EdgeS005G015082F00AtanDown)) = N3.frac (3040919509816272734134247154934408062690716069099846567805991506601215490690306624893020573749197408725214655095553103891662822618626736654527882911) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G015082F00AtanSeries.lo = N3.frac (3040919509787500621199617204643104359761176504038368803028717110482665125712101419036331649692041287124183438722191795986032783898903784046676810081) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6b381621182bc544
  have hBridge52 : q11EdgeS005G015082F00AtanSeries.hi = N3.frac (3040919509816272734134247154934408062690716069099846567805991506601215490690306624893020573749197408725214655095553103891662822618626736654527882911) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7aeb0c92b6ef5afa
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3040919509787500621199617204643104359761176504038368803028717110482665125712101419036331649692041287124183438722191795986032783898903784046676810081 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3040919509787500621199617204643104359761176504038368803028717110482665125712101419036331649692041287124183438722191795986032783898903784046676810081 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanH0) - ((q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanP6) / (13 : Rat))) = q11EdgeS005G015082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3040919509816272734134247154934408062690716069099846567805991506601215490690306624893020573749197408725214655095553103891662822618626736654527882911 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3040919509816272734134247154934408062690716069099846567805991506601215490690306624893020573749197408725214655095553103891662822618626736654527882911 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanH0) + ((q11EdgeS005G015082F00AtanDown * q11EdgeS005G015082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G015082F00AtanUp - q11EdgeS005G015082F00AtanDown)) = q11EdgeS005G015082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d6c8bd11b167bfcd : q11EdgeS005G015082F00AtanShifted.lo = N3.frac (2207707837232991568333022264271237376638128706258458756616032715279035778178906547262777487834927296179160284298645818864436732710601654014503288001102385004671377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd604934eb4cc235 : q11EdgeS005G015082F00AtanShifted.hi = N3.frac (2207707837235735490849452036961053544962186223627891907813258082207768337974124573140018517112990305008127901377906345763482667988564170122351885247897054702997103) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanShifted_exact : atanS q11EdgeS005G015082F00AtanReduced = q11EdgeS005G015082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082F00AtanReduced q11EdgeS005G015082F00AtanRatio q11EdgeS005G015082F00AtanIndex q11EdgeS005G015082F00AtanSeries q11EdgeS005G015082F00AtanShifted
    q11EdgeS005G015082F00AtanIndex_exact q11EdgeS005G015082F00AtanRatio_exact q11EdgeS005G015082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082F00AtanSeries.lo = N3.frac (3040919509787500621199617204643104359761176504038368803028717110482665125712101419036331649692041287124183438722191795986032783898903784046676810081) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6b381621182bc544
  have hBridge9 : q11EdgeS005G015082F00AtanSeries.hi = N3.frac (3040919509816272734134247154934408062690716069099846567805991506601215490690306624893020573749197408725214655095553103891662822618626736654527882911) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7aeb0c92b6ef5afa
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3040919509787500621199617204643104359761176504038368803028717110482665125712101419036331649692041287124183438722191795986032783898903784046676810081 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2207707837232991568333022264271237376638128706258458756616032715279035778178906547262777487834927296179160284298645818864436732710601654014503288001102385004671377 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G015082F00AtanSeries.lo) = N3.frac (2207707837232991568333022264271237376638128706258458756616032715279035778178906547262777487834927296179160284298645818864436732710601654014503288001102385004671377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3040919509816272734134247154934408062690716069099846567805991506601215490690306624893020573749197408725214655095553103891662822618626736654527882911 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2207707837235735490849452036961053544962186223627891907813258082207768337974124573140018517112990305008127901377906345763482667988564170122351885247897054702997103 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G015082F00AtanSeries.hi) = N3.frac (2207707837235735490849452036961053544962186223627891907813258082207768337974124573140018517112990305008127901377906345763482667988564170122351885247897054702997103) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082F00AtanShifted.lo = N3.frac (2207707837232991568333022264271237376638128706258458756616032715279035778178906547262777487834927296179160284298645818864436732710601654014503288001102385004671377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6c8bd11b167bfcd
  have hBridge21 : q11EdgeS005G015082F00AtanShifted.hi = N3.frac (2207707837235735490849452036961053544962186223627891907813258082207768337974124573140018517112990305008127901377906345763482667988564170122351885247897054702997103) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dd604934eb4cc235
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (2207707837232991568333022264271237376638128706258458756616032715279035778178906547262777487834927296179160284298645818864436732710601654014503288001102385004671377 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2207707837232991568333022264271237376638128706258458756616032715279035778178906547262777487834927296179160284298645818864436732710601654014503288001102385004671377 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G015082F00AtanSeries.lo) = q11EdgeS005G015082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (2207707837235735490849452036961053544962186223627891907813258082207768337974124573140018517112990305008127901377906345763482667988564170122351885247897054702997103 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2207707837235735490849452036961053544962186223627891907813258082207768337974124573140018517112990305008127901377906345763482667988564170122351885247897054702997103 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G015082F00AtanSeries.hi) = q11EdgeS005G015082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ce2b0bb74bd8b08f : q11EdgeS005G015082F00AtanPositive.lo = N3.frac (2473435720474595242388693501468738841951102830018210024991212060429761732576097316165756794517781757814677575698309616083141619523670888643299519883519579930751377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6220bfbff46e424 : q11EdgeS005G015082F00AtanPositive.hi = N3.frac (2473435720477339164920023816889202613422728949124775055384863565000437442519754826241496535909027718502835305888906638682694655660572232406550984560309631812111983) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G015082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F00AtanPositive_exact : atanP q11EdgeS005G015082F00AtanMagnitude = q11EdgeS005G015082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082F00AtanMagnitude q11EdgeS005G015082F00AtanReduced q11EdgeS005G015082F00AtanShifted q11EdgeS005G015082F00AtanPositive
    q11EdgeS005G015082F00AtanReduced_exact q11EdgeS005G015082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F00AtanMagnitude = N3.frac (456193218861340029) (417227179750000000) := by simp only [q11EdgeS005G015082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 417227179750000000 < (456193218861340029 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G015082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G015082F00AtanShifted.lo = N3.frac (2207707837232991568333022264271237376638128706258458756616032715279035778178906547262777487834927296179160284298645818864436732710601654014503288001102385004671377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6c8bd11b167bfcd
  have hBridge24 : q11EdgeS005G015082F00AtanShifted.hi = N3.frac (2207707837235735490849452036961053544962186223627891907813258082207768337974124573140018517112990305008127901377906345763482667988564170122351885247897054702997103) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dd604934eb4cc235
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (2207707837235735490849452036961053544962186223627891907813258082207768337974124573140018517112990305008127901377906345763482667988564170122351885247897054702997103 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2473435720474595242388693501468738841951102830018210024991212060429761732576097316165756794517781757814677575698309616083141619523670888643299519883519579930751377 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082F00AtanShifted.hi) = N3.frac (2473435720474595242388693501468738841951102830018210024991212060429761732576097316165756794517781757814677575698309616083141619523670888643299519883519579930751377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (2207707837232991568333022264271237376638128706258458756616032715279035778178906547262777487834927296179160284298645818864436732710601654014503288001102385004671377 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2473435720477339164920023816889202613422728949124775055384863565000437442519754826241496535909027718502835305888906638682694655660572232406550984560309631812111983 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082F00AtanShifted.lo) = N3.frac (2473435720477339164920023816889202613422728949124775055384863565000437442519754826241496535909027718502835305888906638682694655660572232406550984560309631812111983) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G015082F00AtanPositive.lo = N3.frac (2473435720474595242388693501468738841951102830018210024991212060429761732576097316165756794517781757814677575698309616083141619523670888643299519883519579930751377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ce2b0bb74bd8b08f
  have hBridge46 : q11EdgeS005G015082F00AtanPositive.hi = N3.frac (2473435720477339164920023816889202613422728949124775055384863565000437442519754826241496535909027718502835305888906638682694655660572232406550984560309631812111983) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c6220bfbff46e424
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2473435720474595242388693501468738841951102830018210024991212060429761732576097316165756794517781757814677575698309616083141619523670888643299519883519579930751377 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2473435720474595242388693501468738841951102830018210024991212060429761732576097316165756794517781757814677575698309616083141619523670888643299519883519579930751377 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082F00AtanShifted.hi) = q11EdgeS005G015082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2473435720477339164920023816889202613422728949124775055384863565000437442519754826241496535909027718502835305888906638682694655660572232406550984560309631812111983 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2473435720477339164920023816889202613422728949124775055384863565000437442519754826241496535909027718502835305888906638682694655660572232406550984560309631812111983 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082F00AtanShifted.lo) = q11EdgeS005G015082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G015082F00AtanValue_exact : atanI q11EdgeS005G015082F00AtanArgument = q11EdgeS005G015082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082F00AtanArgument q11EdgeS005G015082F00AtanMagnitude q11EdgeS005G015082F00AtanPositive q11EdgeS005G015082F00AtanValue
    q11EdgeS005G015082F00AtanMagnitude_exact q11EdgeS005G015082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F00AtanArgument = N3.frac (456193218861340029) (417227179750000000) := by simp only [q11EdgeS005G015082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 417227179750000000 ≤ (456193218861340029 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G015082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082F00AtanPositive.lo = N3.frac (2473435720474595242388693501468738841951102830018210024991212060429761732576097316165756794517781757814677575698309616083141619523670888643299519883519579930751377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ce2b0bb74bd8b08f
  have hBridge10 : q11EdgeS005G015082F00AtanPositive.hi = N3.frac (2473435720477339164920023816889202613422728949124775055384863565000437442519754826241496535909027718502835305888906638682694655660572232406550984560309631812111983) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c6220bfbff46e424
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (912574590194 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (2473435720474595242388693501468738841951102830018210024991212060429761732576097316165756794517781757814677575698309616083141619523670888643299519883519579930751377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 541112889385418744901856769154950834380789788414700447590049355635558317266599108296401606272644934028656002395552454295064736005744301054547245628187884023447552 rfl
  have hInt13 : (2473435720474595242388693501468738841951102830018210024991212060429761732576097316165756794517781757814677575698309616083141619523670888643299519883519579930751377 : Int) * 1099511627776 < ((912574590194 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2438995656744101884611863578271425004904437739973929582097847484064184105369991263541621015994654206072764169392213076785508749993332135552428754371812115976552447 rfl
  have hBridge14 : (rdn q11EdgeS005G015082F00AtanPositive.lo) = N3.frac (912574590194) 1099511627776 := root129_rdn_cert (912574590194 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((912574590196 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (2473435720477339164920023816889202613422728949124775055384863565000437442519754826241496535909027718502835305888906638682694655660572232406550984560309631812111983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 577979072170135582077771653332280211632533636148750264877306392311114045053732840880508097026556842427986878301404696141838511861031361641166916306479020725239807 rfl
  have hInt17 : (2473435720477339164920023816889202613422728949124775055384863565000437442519754826241496535909027718502835305888906638682694655660572232406550984560309631812111983 : Int) * 1099511627776 ≤ (912574590196 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2402129473959385047435948694094095627652693892239879764810590447388628377582857530957514525240742297673433293486360834938734974138045074965809083693520979274760192 rfl
  have hBridge18 : (rup q11EdgeS005G015082F00AtanPositive.hi) = N3.frac (912574590196) 1099511627776 := root129_rup_cert (912574590196 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G015082F00AtanValue.lo = N3.frac (456287295097) (549755813888) := by simp only [q11EdgeS005G015082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G015082F00AtanValue.hi = N3.frac (228143647549) (274877906944) := by simp only [q11EdgeS005G015082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (912574590194 : Int) * 549755813888 = (456287295097 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G015082F00AtanPositive.lo) = q11EdgeS005G015082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (912574590196 : Int) * 274877906944 = (228143647549 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G015082F00AtanPositive.hi) = q11EdgeS005G015082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G015082F00 : EV := ⟨⟨((280412187657 : Rat) / 1099511627776), ((140206093831 : Rat) / 549755813888)⟩, ⟨((126238656007 : Rat) / 274877906944), ((252477312015 : Rat) / 549755813888)⟩, ⟨((456287295097 : Rat) / 549755813888), ((228143647549 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G015082F00AtU_exact : edge q11EdgeS005G015082F00U q11EdgeS005G015082Y = q11EdgeS005G015082F00 := by
  refine q11Edge082_exact q11EdgeS005G015082F00U q11EdgeS005G015082Y q11EdgeS005G015082F00LogArgument q11EdgeS005G015082F00AtanArgument q11EdgeS005G015082F00LogValue q11EdgeS005G015082F00AtanValue q11EdgeS005G015082F00
    q11EdgeS005G015082F00LogArgument_exact q11EdgeS005G015082F00AtanArgument_exact q11EdgeS005G015082F00LogValue_exact q11EdgeS005G015082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F00U = N3.frac (456193218861340029) (390560945858605000) := by simp only [q11EdgeS005G015082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 390560945858605000 ≤ (456193218861340029 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G015082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082F00LogValue.lo = N3.frac (126238656007) (137438953472) := by simp only [q11EdgeS005G015082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082F00LogValue.hi = N3.frac (252477312015) (274877906944) := by simp only [q11EdgeS005G015082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (126238656007 : Int) * (274877906944 : Int) = (126238656007 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.lo) = N3.frac (126238656007) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (252477312015 : Int) * (549755813888 : Int) = (252477312015 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.hi) = N3.frac (252477312015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082F00AtanValue.lo = N3.frac (456287295097) (549755813888) := by simp only [q11EdgeS005G015082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082F00AtanValue.hi = N3.frac (228143647549) (274877906944) := by simp only [q11EdgeS005G015082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((126238656007 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-148639250937 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.lo) - (1 : Rat)) = N3.frac (-148639250937) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (107356575331682247371653120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (456193218861340029 : Int) * (-148639250937 : Int) * (107356575331682247371653120000 : Int) = (-67808218334088481978613857173 : Int) * 390560945858605000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.lo) - (1 : Rat))) = N3.frac (-67808218334088481978613857173) (107356575331682247371653120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (456287295097 : Int) * (2683914383292056184291328 : Int) = (2379693266113466408571875 : Int) * 78112189171721 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082F00AtanValue.lo) = N3.frac (2379693266113466408571875) (2683914383292056184291328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (107356575331682247371653120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2683914383292056184291328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (107356575331682247371653120000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-67808218334088481978613857173 : Int) * 2683914383292056184291328 + (2379693266113466408571875 : Int) * 107356575331682247371653120000) * (107356575331682247371653120000 : Int) = (27379512310450174364261142827 : Int) * 107356575331682247371653120000 * 2683914383292056184291328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F00AtanValue.lo)) = N3.frac (27379512310450174364261142827) (107356575331682247371653120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((252477312015 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-297278501873 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.hi) - (1 : Rat)) = N3.frac (-297278501873) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (456193218861340029 : Int) * (-297278501873 : Int) * (214713150663364494743306240000 : Int) = (-135616436667720770738366374317 : Int) * 390560945858605000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.hi) - (1 : Rat))) = N3.frac (-135616436667720770738366374317) (214713150663364494743306240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1341957191646028092145664 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (228143647549 : Int) * (1341957191646028092145664 : Int) = (1189846633059340874159375 : Int) * 78112189171721 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082F00AtanValue.hi) = N3.frac (1189846633059340874159375) (1341957191646028092145664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1341957191646028092145664 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-135616436667720770738366374317 : Int) * 1341957191646028092145664 + (1189846633059340874159375 : Int) * 214713150663364494743306240000) * (214713150663364494743306240000 : Int) = (54759024621773769127133625683 : Int) * 214713150663364494743306240000 * 1341957191646028092145664 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F00AtanValue.hi)) = N3.frac (54759024621773769127133625683) (214713150663364494743306240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (107356575331682247371653120000 : Nat) := by decide +kernel
  have hInt79 : (280412187657 : Int) * 107356575331682247371653120000 ≤ (27379512310450174364261142827 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (27379512310450174364261142827 : Int) * 1099511627776 < ((280412187657 : Int)+1) * 107356575331682247371653120000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F00AtanValue.lo))) = N3.frac (280412187657) 1099511627776 := root129_rdn_cert (280412187657 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (214713150663364494743306240000 : Nat) := by decide +kernel
  have hInt83 : ((280412187662 : Int)-1) * 214713150663364494743306240000 < (54759024621773769127133625683 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (54759024621773769127133625683 : Int) * 1099511627776 ≤ (280412187662 : Int) * 214713150663364494743306240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F00AtanValue.hi))) = N3.frac (280412187662) 1099511627776 := root129_rup_cert (280412187662 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082F00.g.lo = N3.frac (280412187657) (1099511627776) := by simp only [q11EdgeS005G015082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (280412187657 : Int) * 1099511627776 = (280412187657 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F00AtanValue.lo))) = q11EdgeS005G015082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082F00.g.hi = N3.frac (140206093831) (549755813888) := by simp only [q11EdgeS005G015082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (280412187662 : Int) * 549755813888 = (140206093831 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F00AtanValue.hi))) = q11EdgeS005G015082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082F00.l.lo = N3.frac (126238656007) (274877906944) := by simp only [q11EdgeS005G015082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (126238656007 : Int) * 274877906944 = (126238656007 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.lo) = q11EdgeS005G015082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082F00.l.hi = N3.frac (252477312015) (549755813888) := by simp only [q11EdgeS005G015082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (252477312015 : Int) * 549755813888 = (252477312015 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F00LogValue.hi) = q11EdgeS005G015082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082F00.a.lo = N3.frac (456287295097) (549755813888) := by simp only [q11EdgeS005G015082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (456287295097 : Int) * 549755813888 = (456287295097 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082F00AtanValue.lo = q11EdgeS005G015082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082F00.a.hi = N3.frac (228143647549) (274877906944) := by simp only [q11EdgeS005G015082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (228143647549 : Int) * 274877906944 = (228143647549 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082F00AtanValue.hi = q11EdgeS005G015082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082F00_exact : edge (q11EdgeS005G015082X + frequencyEdge 0) q11EdgeS005G015082Y = q11EdgeS005G015082F00 := by
  rw [q11EdgeS005G015082F00U_exact]
  exact q11EdgeS005G015082F00AtU_exact

end Li2Lean.P0.Q11Data
end
