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

def q11EdgeS005G015082P08U : Rat := ((-227288436391218721 : Rat) / 390560945858605000)
def q11EdgeS005G015082P08LogArgument : Rat := ((225738552839303888675572799660875841 : Rat) / 152537852429968186100652546025000000)
def q11EdgeS005G015082P08AtanArgument : Rat := ((-227288436391218721 : Rat) / 417227179750000000)
theorem q11EdgeS005G015082P08U_exact : q11EdgeS005G015082X - pinnedEdge 8 = q11EdgeS005G015082P08U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 32 - (40 : Int) * 390560945858605000) * (390560945858605000 : Int) = (-227288436391218721 : Int) * 390560945858605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X - pinnedEdge 8) = N3.frac (-227288436391218721) (390560945858605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082P08U = N3.frac (-227288436391218721) (390560945858605000) := by simp only [q11EdgeS005G015082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-227288436391218721 : Int) * 390560945858605000 = (-227288436391218721 : Int) * 390560945858605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X - pinnedEdge 8) = q11EdgeS005G015082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082P08LogArgument_exact : q11EdgeS005G015082P08U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082P08LogArgument := by
  have hBridge1 : q11EdgeS005G015082P08U = N3.frac (-227288436391218721) (390560945858605000) := by simp only [q11EdgeS005G015082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-227288436391218721 : Int) * (-227288436391218721 : Int) * (152537852429968186100652546025000000 : Int) = (51660033317165078613072799660875841 : Int) * 390560945858605000 * 390560945858605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P08U * q11EdgeS005G015082P08U) = N3.frac (51660033317165078613072799660875841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08U ^ 2) = (q11EdgeS005G015082P08U * q11EdgeS005G015082P08U) := pow_two q11EdgeS005G015082P08U
  have hBridge8 : (q11EdgeS005G015082P08U ^ 2) = N3.frac (51660033317165078613072799660875841) (152537852429968186100652546025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((51660033317165078613072799660875841 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 152537852429968186100652546025000000) * (152537852429968186100652546025000000 : Int) = (225738552839303888675572799660875841 : Int) * 152537852429968186100652546025000000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082P08U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (225738552839303888675572799660875841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082P08LogArgument = N3.frac (225738552839303888675572799660875841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (225738552839303888675572799660875841 : Int) * 152537852429968186100652546025000000 = (225738552839303888675572799660875841 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082P08U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082P08AtanArgument_exact : q11EdgeS005G015082P08U / q11EdgeS005G015082Y = q11EdgeS005G015082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G015082P08U = N3.frac (-227288436391218721) (390560945858605000) := by simp only [q11EdgeS005G015082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-227288436391218721 : Int) * 78112189171721 * (417227179750000000 : Int) = (-227288436391218721 : Int) * 390560945858605000 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P08U / q11EdgeS005G015082Y) = N3.frac (-227288436391218721) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082P08AtanArgument = N3.frac (-227288436391218721) (417227179750000000) := by simp only [q11EdgeS005G015082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-227288436391218721 : Int) * 417227179750000000 = (-227288436391218721 : Int) * 417227179750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P08U / q11EdgeS005G015082Y) = q11EdgeS005G015082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082P08LogK : Int := 1
def q11EdgeS005G015082P08LogDown : Rat := ((406787823039 : Rat) / 549755813888)
def q11EdgeS005G015082P08LogUp : Rat := ((813575646079 : Rat) / 1099511627776)
def q11EdgeS005G015082P08LogY : Rat := ((-142967990849 : Rat) / 956543636927)
theorem q11EdgeS005G015082P08LogK_exact : logRed q11EdgeS005G015082P08LogArgument = q11EdgeS005G015082P08LogK := by
  have hBridge1 : q11EdgeS005G015082P08LogArgument = N3.frac (225738552839303888675572799660875841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (152537852429968186100652546025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-21778173799455898213364138752914239 : Int) * 225738552839303888675572799660875841 + (32229203169286052241726145967994956 : Int) * 152537852429968186100652546025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082P08LogArgument.num = (225738552839303888675572799660875841 : Int) ∧ q11EdgeS005G015082P08LogArgument.den = (152537852429968186100652546025000000 : Nat) := N3.canonical hInt2 (-21778173799455898213364138752914239) (32229203169286052241726145967994956) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 117 ≤ 225738552839303888675572799660875841 := by decide +kernel
  have hInt6 : (225738552839303888675572799660875841 : Nat) < 2 ^ (117 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 225738552839303888675572799660875841 = 117 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 152537852429968186100652546025000000 := by decide +kernel
  have hInt9 : (152537852429968186100652546025000000 : Nat) < 2 ^ (116 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 152537852429968186100652546025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (305075704859936372201305092050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (225738552839303888675572799660875841 : Int) * 1 * (305075704859936372201305092050000000 : Int) = (225738552839303888675572799660875841 : Int) * 152537852429968186100652546025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P08LogArgument / pow2z (1 : Int)) = N3.frac (225738552839303888675572799660875841) (305075704859936372201305092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (305075704859936372201305092050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (225738552839303888675572799660875841 : Int) * 3 ≤ (4 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (305075704859936372201305092050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 305075704859936372201305092050000000 ≤ (225738552839303888675572799660875841 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G015082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (117 : Int) - 116 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 225738552839303888675572799660875841 : Int) - (Nat.log2 152537852429968186100652546025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G015082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G015082P08LogDown_exact : rdn (q11EdgeS005G015082P08LogArgument / pow2z q11EdgeS005G015082P08LogK) = q11EdgeS005G015082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G015082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P08LogArgument = N3.frac (225738552839303888675572799660875841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (305075704859936372201305092050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (225738552839303888675572799660875841 : Int) * 1 * (305075704859936372201305092050000000 : Int) = (225738552839303888675572799660875841 : Int) * 152537852429968186100652546025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P08LogArgument / pow2z q11EdgeS005G015082P08LogK) = N3.frac (225738552839303888675572799660875841) (305075704859936372201305092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (305075704859936372201305092050000000 : Nat) := by decide +kernel
  have hInt17 : (813575646078 : Int) * 305075704859936372201305092050000000 ≤ (225738552839303888675572799660875841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (225738552839303888675572799660875841 : Int) * 1099511627776 < ((813575646078 : Int)+1) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082P08LogArgument / pow2z q11EdgeS005G015082P08LogK)) = N3.frac (813575646078) 1099511627776 := root129_rdn_cert (813575646078 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P08LogDown = N3.frac (406787823039) (549755813888) := by simp only [q11EdgeS005G015082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (813575646078 : Int) * 549755813888 = (406787823039 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082P08LogArgument / pow2z q11EdgeS005G015082P08LogK)) = q11EdgeS005G015082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P08LogUp_exact : rup (q11EdgeS005G015082P08LogArgument / pow2z q11EdgeS005G015082P08LogK) = q11EdgeS005G015082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G015082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G015082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P08LogArgument = N3.frac (225738552839303888675572799660875841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (305075704859936372201305092050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (225738552839303888675572799660875841 : Int) * 1 * (305075704859936372201305092050000000 : Int) = (225738552839303888675572799660875841 : Int) * 152537852429968186100652546025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P08LogArgument / pow2z q11EdgeS005G015082P08LogK) = N3.frac (225738552839303888675572799660875841) (305075704859936372201305092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (305075704859936372201305092050000000 : Nat) := by decide +kernel
  have hInt17 : ((813575646079 : Int)-1) * 305075704859936372201305092050000000 < (225738552839303888675572799660875841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (225738552839303888675572799660875841 : Int) * 1099511627776 ≤ (813575646079 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082P08LogArgument / pow2z q11EdgeS005G015082P08LogK)) = N3.frac (813575646079) 1099511627776 := root129_rup_cert (813575646079 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082P08LogUp = N3.frac (813575646079) (1099511627776) := by simp only [q11EdgeS005G015082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (813575646079 : Int) * 1099511627776 = (813575646079 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082P08LogArgument / pow2z q11EdgeS005G015082P08LogK)) = q11EdgeS005G015082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082P08LogY_exact : logCoordinate q11EdgeS005G015082P08LogDown = q11EdgeS005G015082P08LogY := by
  have hBridge1 : q11EdgeS005G015082P08LogDown = N3.frac (406787823039) (549755813888) := by simp only [q11EdgeS005G015082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((406787823039 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-142967990849 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082P08LogDown - (1 : Rat)) = N3.frac (-142967990849) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((406787823039 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (956543636927 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082P08LogDown + (1 : Rat)) = N3.frac (956543636927) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-142967990849 : Int) * 549755813888 * (956543636927 : Int) = (-142967990849 : Int) * 549755813888 * (956543636927 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082P08LogDown - (1 : Rat)) / (q11EdgeS005G015082P08LogDown + (1 : Rat))) = N3.frac (-142967990849) (956543636927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082P08LogDown = ((q11EdgeS005G015082P08LogDown - (1 : Rat)) / (q11EdgeS005G015082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082P08LogDown = N3.frac (-142967990849) (956543636927) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-142967990849 : Int) * 956543636927 = (-142967990849 : Int) * 956543636927 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082P08LogDown = q11EdgeS005G015082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082P08LogH0 : Rat := ((2238807660843233554988389128994154649666642971434466863151994360308135765749100409427997353494390640607782305980058199562092 : Rat) / 2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785)
def q11EdgeS005G015082P08LogH1 : Rat := ((820532830972811707589801033787345311163229568858750248829229891628647735974396539656473842706612707 : Rat) / 2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665)
def q11EdgeS005G015082P08LogH2 : Rat := ((539458166364607514533916088623739418327013364878911555871902805547756787552 : Rat) / 2654189711091447270637597240992194929060217914281362195385243024861093701385)
def q11EdgeS005G015082P08LogH3 : Rat := ((84347249724903202339362875290539164151891949545455 : Rat) / 580166145606932546945851835518213780383185291993013)
def q11EdgeS005G015082P08LogH4 : Rat := ((10248691640467454107703828 : Rat) / 90582597205207707402329571)
def q11EdgeS005G015082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P08LogP1 : Rat := ((20439846407399747740801 : Rat) / 914975729345532398003329)
def q11EdgeS005G015082P08LogP2 : Rat := ((417787321158092374496195172560289503480121601 : Rat) / 837180585291388956631820830473612958705895082241)
def q11EdgeS005G015082P08LogP3 : Rat := ((8539508675430399037588402586690898049389315578105630244212509142401 : Rat) / 765999916620908303214313778064125520652299542361143490731671868646780289)
def q11EdgeS005G015082P08LogP4 : Rat := ((174546245720455020247581410548037347127761661609084690833692948488221939638225357746803201 : Rat) / 700871332388832579436042308989151408406679868789416705650416208955005640433914424888028153582081)
def q11EdgeS005G015082P08LogP5 : Rat := ((3567698453514356139404687253768002451142093769791695687031978107276463604102842647125147801716143390379705104001 : Rat) / 641280258529847153000544810800775673309699668393683237056986338549871044646535135837806728731644274831229983483512747649)
def q11EdgeS005G015082P08LogP6 : Rat := ((72923208417751048255580873268435750055307638341360558593725101941379413955413617084188134596901934202998653566729256887292008496044801 : Rat) / 586755872263238472597260888990003800406795429193489484117618056806494585639994525405826105967262879238765609469838621034408528894744446238923521)
theorem q11EdgeS005G015082P08LogH6_exact : hsum (q11EdgeS005G015082P08LogY ^ 2) 6 0 = q11EdgeS005G015082P08LogH6 := by
  have hBridge1 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge8 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082P08LogH5_exact : hsum (q11EdgeS005G015082P08LogY ^ 2) 5 1 = q11EdgeS005G015082P08LogH5 := by
  have hBridge1 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge8 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20439846407399747740801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 914975729345532398003329 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH6)) = q11EdgeS005G015082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P08LogY ^ 2) 5 0 q11EdgeS005G015082P08LogH6 q11EdgeS005G015082P08LogH5 q11EdgeS005G015082P08LogH6_exact hBridge32
theorem q11EdgeS005G015082P08LogH4_exact : hsum (q11EdgeS005G015082P08LogY ^ 2) 4 2 = q11EdgeS005G015082P08LogH4 := by
  have hBridge1 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge8 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P08LogH4 = N3.frac (10248691640467454107703828) (90582597205207707402329571) := by simp only [q11EdgeS005G015082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10064733022800856378036619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20439846407399747740801 : Int) * (1 : Int) * (10064733022800856378036619 : Int) = (20439846407399747740801 : Int) * 914975729345532398003329 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH5) = N3.frac (20439846407399747740801) (10064733022800856378036619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10064733022800856378036619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (90582597205207707402329571 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10064733022800856378036619 + (20439846407399747740801 : Int) * 9) * (90582597205207707402329571 : Int) = (10248691640467454107703828 : Int) * 9 * 10064733022800856378036619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH5)) = N3.frac (10248691640467454107703828) (90582597205207707402329571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90582597205207707402329571 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90582597205207707402329571 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10248691640467454107703828 : Int) * 90582597205207707402329571 = (10248691640467454107703828 : Int) * 90582597205207707402329571 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH5)) = q11EdgeS005G015082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P08LogY ^ 2) 4 1 q11EdgeS005G015082P08LogH5 q11EdgeS005G015082P08LogH4 q11EdgeS005G015082P08LogH5_exact hBridge32
theorem q11EdgeS005G015082P08LogH3_exact : hsum (q11EdgeS005G015082P08LogY ^ 2) 3 3 = q11EdgeS005G015082P08LogH3 := by
  have hBridge1 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge8 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P08LogH3 = N3.frac (84347249724903202339362875290539164151891949545455) (580166145606932546945851835518213780383185291993013) := by simp only [q11EdgeS005G015082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P08LogH4 = N3.frac (10248691640467454107703828) (90582597205207707402329571) := by simp only [q11EdgeS005G015082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (90582597205207707402329571 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (82880877943847506706550262216887682911883613141859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20439846407399747740801 : Int) * (10248691640467454107703828 : Int) * (82880877943847506706550262216887682911883613141859 : Int) = (209481683007956518973230439093068748572619486228 : Int) * 914975729345532398003329 * 90582597205207707402329571 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH4) = N3.frac (209481683007956518973230439093068748572619486228) (82880877943847506706550262216887682911883613141859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (82880877943847506706550262216887682911883613141859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (580166145606932546945851835518213780383185291993013 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 82880877943847506706550262216887682911883613141859 + (209481683007956518973230439093068748572619486228 : Int) * 7) * (580166145606932546945851835518213780383185291993013 : Int) = (84347249724903202339362875290539164151891949545455 : Int) * 7 * 82880877943847506706550262216887682911883613141859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH4)) = N3.frac (84347249724903202339362875290539164151891949545455) (580166145606932546945851835518213780383185291993013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (580166145606932546945851835518213780383185291993013 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (580166145606932546945851835518213780383185291993013 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (84347249724903202339362875290539164151891949545455 : Int) * 580166145606932546945851835518213780383185291993013 = (84347249724903202339362875290539164151891949545455 : Int) * 580166145606932546945851835518213780383185291993013 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH4)) = q11EdgeS005G015082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P08LogY ^ 2) 3 2 q11EdgeS005G015082P08LogH4 q11EdgeS005G015082P08LogH3 q11EdgeS005G015082P08LogH4_exact hBridge32
theorem q11EdgeS005G015082P08LogH2_exact : hsum (q11EdgeS005G015082P08LogY ^ 2) 2 4 = q11EdgeS005G015082P08LogH2 := by
  have hBridge1 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge8 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P08LogH2 = N3.frac (539458166364607514533916088623739418327013364878911555871902805547756787552) (2654189711091447270637597240992194929060217914281362195385243024861093701385) := by simp only [q11EdgeS005G015082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P08LogH3 = N3.frac (84347249724903202339362875290539164151891949545455) (580166145606932546945851835518213780383185291993013) := by simp only [q11EdgeS005G015082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (580166145606932546945851835518213780383185291993013 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (530837942218289454127519448198438985812043582856272439077048604972218740277 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20439846407399747740801 : Int) * (84347249724903202339362875290539164151891949545455 : Int) * (530837942218289454127519448198438985812043582856272439077048604972218740277 : Int) = (1724044829263612081279328085060086502993956404527823358970840115107609455 : Int) * 914975729345532398003329 * 580166145606932546945851835518213780383185291993013 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH3) = N3.frac (1724044829263612081279328085060086502993956404527823358970840115107609455) (530837942218289454127519448198438985812043582856272439077048604972218740277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (530837942218289454127519448198438985812043582856272439077048604972218740277 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2654189711091447270637597240992194929060217914281362195385243024861093701385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 530837942218289454127519448198438985812043582856272439077048604972218740277 + (1724044829263612081279328085060086502993956404527823358970840115107609455 : Int) * 5) * (2654189711091447270637597240992194929060217914281362195385243024861093701385 : Int) = (539458166364607514533916088623739418327013364878911555871902805547756787552 : Int) * 5 * 530837942218289454127519448198438985812043582856272439077048604972218740277 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH3)) = N3.frac (539458166364607514533916088623739418327013364878911555871902805547756787552) (2654189711091447270637597240992194929060217914281362195385243024861093701385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2654189711091447270637597240992194929060217914281362195385243024861093701385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2654189711091447270637597240992194929060217914281362195385243024861093701385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (539458166364607514533916088623739418327013364878911555871902805547756787552 : Int) * 2654189711091447270637597240992194929060217914281362195385243024861093701385 = (539458166364607514533916088623739418327013364878911555871902805547756787552 : Int) * 2654189711091447270637597240992194929060217914281362195385243024861093701385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH3)) = q11EdgeS005G015082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P08LogY ^ 2) 2 3 q11EdgeS005G015082P08LogH3 q11EdgeS005G015082P08LogH2 q11EdgeS005G015082P08LogH3_exact hBridge32
theorem q11EdgeS005G015082P08LogH1_exact : hsum (q11EdgeS005G015082P08LogY ^ 2) 1 5 = q11EdgeS005G015082P08LogH1 := by
  have hBridge1 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge8 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P08LogH1 = N3.frac (820532830972811707589801033787345311163229568858750248829229891628647735974396539656473842706612707) (2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665) := by simp only [q11EdgeS005G015082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P08LogH2 = N3.frac (539458166364607514533916088623739418327013364878911555871902805547756787552) (2654189711091447270637597240992194929060217914281362195385243024861093701385) := by simp only [q11EdgeS005G015082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2654189711091447270637597240992194929060217914281362195385243024861093701385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20439846407399747740801 : Int) * (539458166364607514533916088623739418327013364878911555871902805547756787552 : Int) * (2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 : Int) = (11026442063710078341172166904875434453514320406973953802999170285616221273225378910801325319309152 : Int) * 914975729345532398003329 * 2654189711091447270637597240992194929060217914281362195385243024861093701385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH2) = N3.frac (11026442063710078341172166904875434453514320406973953802999170285616221273225378910801325319309152) (2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 + (11026442063710078341172166904875434453514320406973953802999170285616221273225378910801325319309152 : Int) * 3) * (2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 : Int) = (820532830972811707589801033787345311163229568858750248829229891628647735974396539656473842706612707 : Int) * 3 * 2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH2)) = N3.frac (820532830972811707589801033787345311163229568858750248829229891628647735974396539656473842706612707) (2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (820532830972811707589801033787345311163229568858750248829229891628647735974396539656473842706612707 : Int) * 2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 = (820532830972811707589801033787345311163229568858750248829229891628647735974396539656473842706612707 : Int) * 2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH2)) = q11EdgeS005G015082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P08LogY ^ 2) 1 4 q11EdgeS005G015082P08LogH2 q11EdgeS005G015082P08LogH1 q11EdgeS005G015082P08LogH2_exact hBridge32
theorem q11EdgeS005G015082P08LogH0_exact : hsum (q11EdgeS005G015082P08LogY ^ 2) 0 6 = q11EdgeS005G015082P08LogH0 := by
  have hBridge1 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge8 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082P08LogH0 = N3.frac (2238807660843233554988389128994154649666642971434466863151994360308135765749100409427997353494390640607782305980058199562092) (2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785) := by simp only [q11EdgeS005G015082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082P08LogH1 = N3.frac (820532830972811707589801033787345311163229568858750248829229891628647735974396539656473842706612707) (2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665) := by simp only [q11EdgeS005G015082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20439846407399747740801 : Int) * (820532830972811707589801033787345311163229568858750248829229891628647735974396539656473842706612707 : Int) * (2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 : Int) = (16771565037313169841501359569466941648533620450354446749536697232832596048856163749997038439243228317570413209686528958307 : Int) * 914975729345532398003329 * 2428519166727304887745886600647409630129145745355328885078692164029094544103513482237017552161910665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH1) = N3.frac (16771565037313169841501359569466941648533620450354446749536697232832596048856163749997038439243228317570413209686528958307) (2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 + (16771565037313169841501359569466941648533620450354446749536697232832596048856163749997038439243228317570413209686528958307 : Int) * 1) * (2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 : Int) = (2238807660843233554988389128994154649666642971434466863151994360308135765749100409427997353494390640607782305980058199562092 : Int) * 1 * 2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH1)) = N3.frac (2238807660843233554988389128994154649666642971434466863151994360308135765749100409427997353494390640607782305980058199562092) (2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2238807660843233554988389128994154649666642971434466863151994360308135765749100409427997353494390640607782305980058199562092 : Int) * 2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 = (2238807660843233554988389128994154649666642971434466863151994360308135765749100409427997353494390640607782305980058199562092 : Int) * 2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082P08LogY ^ 2) * q11EdgeS005G015082P08LogH1)) = q11EdgeS005G015082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082P08LogY ^ 2) 0 5 q11EdgeS005G015082P08LogH1 q11EdgeS005G015082P08LogH0 q11EdgeS005G015082P08LogH1_exact hBridge32
theorem q11EdgeS005G015082P08LogP0_exact : (q11EdgeS005G015082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P08LogP0 := by
  have hBridge1 : q11EdgeS005G015082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082P08LogP1_exact : (q11EdgeS005G015082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P08LogP1 := by
  have hBridge1 : q11EdgeS005G015082P08LogP1 = N3.frac (20439846407399747740801) (914975729345532398003329) := by simp only [q11EdgeS005G015082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge10 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (20439846407399747740801 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 1 * 914975729345532398003329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P08LogP0 * (q11EdgeS005G015082P08LogY ^ 2)) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20439846407399747740801 : Int) * 914975729345532398003329 = (20439846407399747740801 : Int) * 914975729345532398003329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P08LogP0 * (q11EdgeS005G015082P08LogY ^ 2)) = q11EdgeS005G015082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P08LogY ^ 2) 0 q11EdgeS005G015082P08LogP0 q11EdgeS005G015082P08LogP1 q11EdgeS005G015082P08LogP0_exact hBridge19
theorem q11EdgeS005G015082P08LogP2_exact : (q11EdgeS005G015082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P08LogP2 := by
  have hBridge1 : q11EdgeS005G015082P08LogP2 = N3.frac (417787321158092374496195172560289503480121601) (837180585291388956631820830473612958705895082241) := by simp only [q11EdgeS005G015082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P08LogP1 = N3.frac (20439846407399747740801) (914975729345532398003329) := by simp only [q11EdgeS005G015082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge10 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge9.trans hBridge8
  have hInt11 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (837180585291388956631820830473612958705895082241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20439846407399747740801 : Int) * (20439846407399747740801 : Int) * (837180585291388956631820830473612958705895082241 : Int) = (417787321158092374496195172560289503480121601 : Int) * 914975729345532398003329 * 914975729345532398003329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P08LogP1 * (q11EdgeS005G015082P08LogY ^ 2)) = N3.frac (417787321158092374496195172560289503480121601) (837180585291388956631820830473612958705895082241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (837180585291388956631820830473612958705895082241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (837180585291388956631820830473612958705895082241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (417787321158092374496195172560289503480121601 : Int) * 837180585291388956631820830473612958705895082241 = (417787321158092374496195172560289503480121601 : Int) * 837180585291388956631820830473612958705895082241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P08LogP1 * (q11EdgeS005G015082P08LogY ^ 2)) = q11EdgeS005G015082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P08LogY ^ 2) 1 q11EdgeS005G015082P08LogP1 q11EdgeS005G015082P08LogP2 q11EdgeS005G015082P08LogP1_exact hBridge19
theorem q11EdgeS005G015082P08LogP3_exact : (q11EdgeS005G015082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P08LogP3 := by
  have hBridge1 : q11EdgeS005G015082P08LogP3 = N3.frac (8539508675430399037588402586690898049389315578105630244212509142401) (765999916620908303214313778064125520652299542361143490731671868646780289) := by simp only [q11EdgeS005G015082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P08LogP2 = N3.frac (417787321158092374496195172560289503480121601) (837180585291388956631820830473612958705895082241) := by simp only [q11EdgeS005G015082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge10 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge9.trans hBridge8
  have hInt11 : (837180585291388956631820830473612958705895082241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (765999916620908303214313778064125520652299542361143490731671868646780289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (417787321158092374496195172560289503480121601 : Int) * (20439846407399747740801 : Int) * (765999916620908303214313778064125520652299542361143490731671868646780289 : Int) = (8539508675430399037588402586690898049389315578105630244212509142401 : Int) * 837180585291388956631820830473612958705895082241 * 914975729345532398003329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P08LogP2 * (q11EdgeS005G015082P08LogY ^ 2)) = N3.frac (8539508675430399037588402586690898049389315578105630244212509142401) (765999916620908303214313778064125520652299542361143490731671868646780289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (765999916620908303214313778064125520652299542361143490731671868646780289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (765999916620908303214313778064125520652299542361143490731671868646780289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8539508675430399037588402586690898049389315578105630244212509142401 : Int) * 765999916620908303214313778064125520652299542361143490731671868646780289 = (8539508675430399037588402586690898049389315578105630244212509142401 : Int) * 765999916620908303214313778064125520652299542361143490731671868646780289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P08LogP2 * (q11EdgeS005G015082P08LogY ^ 2)) = q11EdgeS005G015082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P08LogY ^ 2) 2 q11EdgeS005G015082P08LogP2 q11EdgeS005G015082P08LogP3 q11EdgeS005G015082P08LogP2_exact hBridge19
theorem q11EdgeS005G015082P08LogP4_exact : (q11EdgeS005G015082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P08LogP4 := by
  have hBridge1 : q11EdgeS005G015082P08LogP4 = N3.frac (174546245720455020247581410548037347127761661609084690833692948488221939638225357746803201) (700871332388832579436042308989151408406679868789416705650416208955005640433914424888028153582081) := by simp only [q11EdgeS005G015082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P08LogP3 = N3.frac (8539508675430399037588402586690898049389315578105630244212509142401) (765999916620908303214313778064125520652299542361143490731671868646780289) := by simp only [q11EdgeS005G015082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge10 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge9.trans hBridge8
  have hInt11 : (765999916620908303214313778064125520652299542361143490731671868646780289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (700871332388832579436042308989151408406679868789416705650416208955005640433914424888028153582081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8539508675430399037588402586690898049389315578105630244212509142401 : Int) * (20439846407399747740801 : Int) * (700871332388832579436042308989151408406679868789416705650416208955005640433914424888028153582081 : Int) = (174546245720455020247581410548037347127761661609084690833692948488221939638225357746803201 : Int) * 765999916620908303214313778064125520652299542361143490731671868646780289 * 914975729345532398003329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P08LogP3 * (q11EdgeS005G015082P08LogY ^ 2)) = N3.frac (174546245720455020247581410548037347127761661609084690833692948488221939638225357746803201) (700871332388832579436042308989151408406679868789416705650416208955005640433914424888028153582081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (700871332388832579436042308989151408406679868789416705650416208955005640433914424888028153582081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (700871332388832579436042308989151408406679868789416705650416208955005640433914424888028153582081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (174546245720455020247581410548037347127761661609084690833692948488221939638225357746803201 : Int) * 700871332388832579436042308989151408406679868789416705650416208955005640433914424888028153582081 = (174546245720455020247581410548037347127761661609084690833692948488221939638225357746803201 : Int) * 700871332388832579436042308989151408406679868789416705650416208955005640433914424888028153582081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P08LogP3 * (q11EdgeS005G015082P08LogY ^ 2)) = q11EdgeS005G015082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P08LogY ^ 2) 3 q11EdgeS005G015082P08LogP3 q11EdgeS005G015082P08LogP4 q11EdgeS005G015082P08LogP3_exact hBridge19
theorem q11EdgeS005G015082P08LogP5_exact : (q11EdgeS005G015082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P08LogP5 := by
  have hBridge1 : q11EdgeS005G015082P08LogP5 = N3.frac (3567698453514356139404687253768002451142093769791695687031978107276463604102842647125147801716143390379705104001) (641280258529847153000544810800775673309699668393683237056986338549871044646535135837806728731644274831229983483512747649) := by simp only [q11EdgeS005G015082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P08LogP4 = N3.frac (174546245720455020247581410548037347127761661609084690833692948488221939638225357746803201) (700871332388832579436042308989151408406679868789416705650416208955005640433914424888028153582081) := by simp only [q11EdgeS005G015082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge10 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge9.trans hBridge8
  have hInt11 : (700871332388832579436042308989151408406679868789416705650416208955005640433914424888028153582081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (641280258529847153000544810800775673309699668393683237056986338549871044646535135837806728731644274831229983483512747649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174546245720455020247581410548037347127761661609084690833692948488221939638225357746803201 : Int) * (20439846407399747740801 : Int) * (641280258529847153000544810800775673309699668393683237056986338549871044646535135837806728731644274831229983483512747649 : Int) = (3567698453514356139404687253768002451142093769791695687031978107276463604102842647125147801716143390379705104001 : Int) * 700871332388832579436042308989151408406679868789416705650416208955005640433914424888028153582081 * 914975729345532398003329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P08LogP4 * (q11EdgeS005G015082P08LogY ^ 2)) = N3.frac (3567698453514356139404687253768002451142093769791695687031978107276463604102842647125147801716143390379705104001) (641280258529847153000544810800775673309699668393683237056986338549871044646535135837806728731644274831229983483512747649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (641280258529847153000544810800775673309699668393683237056986338549871044646535135837806728731644274831229983483512747649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (641280258529847153000544810800775673309699668393683237056986338549871044646535135837806728731644274831229983483512747649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3567698453514356139404687253768002451142093769791695687031978107276463604102842647125147801716143390379705104001 : Int) * 641280258529847153000544810800775673309699668393683237056986338549871044646535135837806728731644274831229983483512747649 = (3567698453514356139404687253768002451142093769791695687031978107276463604102842647125147801716143390379705104001 : Int) * 641280258529847153000544810800775673309699668393683237056986338549871044646535135837806728731644274831229983483512747649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P08LogP4 * (q11EdgeS005G015082P08LogY ^ 2)) = q11EdgeS005G015082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P08LogY ^ 2) 4 q11EdgeS005G015082P08LogP4 q11EdgeS005G015082P08LogP5 q11EdgeS005G015082P08LogP4_exact hBridge19
theorem q11EdgeS005G015082P08LogP6_exact : (q11EdgeS005G015082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P08LogP6 := by
  have hBridge1 : q11EdgeS005G015082P08LogP6 = N3.frac (72923208417751048255580873268435750055307638341360558593725101941379413955413617084188134596901934202998653566729256887292008496044801) (586755872263238472597260888990003800406795429193489484117618056806494585639994525405826105967262879238765609469838621034408528894744446238923521) := by simp only [q11EdgeS005G015082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082P08LogP5 = N3.frac (3567698453514356139404687253768002451142093769791695687031978107276463604102842647125147801716143390379705104001) (641280258529847153000544810800775673309699668393683237056986338549871044646535135837806728731644274831229983483512747649) := by simp only [q11EdgeS005G015082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge10 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge9.trans hBridge8
  have hInt11 : (641280258529847153000544810800775673309699668393683237056986338549871044646535135837806728731644274831229983483512747649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (586755872263238472597260888990003800406795429193489484117618056806494585639994525405826105967262879238765609469838621034408528894744446238923521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3567698453514356139404687253768002451142093769791695687031978107276463604102842647125147801716143390379705104001 : Int) * (20439846407399747740801 : Int) * (586755872263238472597260888990003800406795429193489484117618056806494585639994525405826105967262879238765609469838621034408528894744446238923521 : Int) = (72923208417751048255580873268435750055307638341360558593725101941379413955413617084188134596901934202998653566729256887292008496044801 : Int) * 641280258529847153000544810800775673309699668393683237056986338549871044646535135837806728731644274831229983483512747649 * 914975729345532398003329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082P08LogP5 * (q11EdgeS005G015082P08LogY ^ 2)) = N3.frac (72923208417751048255580873268435750055307638341360558593725101941379413955413617084188134596901934202998653566729256887292008496044801) (586755872263238472597260888990003800406795429193489484117618056806494585639994525405826105967262879238765609469838621034408528894744446238923521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (586755872263238472597260888990003800406795429193489484117618056806494585639994525405826105967262879238765609469838621034408528894744446238923521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (586755872263238472597260888990003800406795429193489484117618056806494585639994525405826105967262879238765609469838621034408528894744446238923521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (72923208417751048255580873268435750055307638341360558593725101941379413955413617084188134596901934202998653566729256887292008496044801 : Int) * 586755872263238472597260888990003800406795429193489484117618056806494585639994525405826105967262879238765609469838621034408528894744446238923521 = (72923208417751048255580873268435750055307638341360558593725101941379413955413617084188134596901934202998653566729256887292008496044801 : Int) * 586755872263238472597260888990003800406795429193489484117618056806494585639994525405826105967262879238765609469838621034408528894744446238923521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082P08LogP5 * (q11EdgeS005G015082P08LogY ^ 2)) = q11EdgeS005G015082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P08LogY ^ 2) 5 q11EdgeS005G015082P08LogP5 q11EdgeS005G015082P08LogP6 q11EdgeS005G015082P08LogP5_exact hBridge19
def q11EdgeS005G015082P08LogPositive : QI := ⟨((215484875867 : Rat) / 549755813888), ((107742437955 : Rat) / 274877906944)⟩
theorem q11EdgeS005G015082P08LogPositive_exact : logPos q11EdgeS005G015082P08LogArgument q11EdgeS005G015082P08LogK = q11EdgeS005G015082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082P08LogArgument q11EdgeS005G015082P08LogK q11EdgeS005G015082P08LogDown q11EdgeS005G015082P08LogUp q11EdgeS005G015082P08LogY q11EdgeS005G015082P08LogH0 q11EdgeS005G015082P08LogP6 q11EdgeS005G015082P08LogPositive
    q11EdgeS005G015082P08LogDown_exact q11EdgeS005G015082P08LogUp_exact q11EdgeS005G015082P08LogY_exact q11EdgeS005G015082P08LogH0_exact q11EdgeS005G015082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P08LogDown = N3.frac (406787823039) (549755813888) := by simp only [q11EdgeS005G015082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P08LogUp = N3.frac (813575646079) (1099511627776) := by simp only [q11EdgeS005G015082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P08LogY = N3.frac (-142967990849) (956543636927) := by simp only [q11EdgeS005G015082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082P08LogH0 = N3.frac (2238807660843233554988389128994154649666642971434466863151994360308135765749100409427997353494390640607782305980058199562092) (2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785) := by simp only [q11EdgeS005G015082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P08LogP6 = N3.frac (72923208417751048255580873268435750055307638341360558593725101941379413955413617084188134596901934202998653566729256887292008496044801) (586755872263238472597260888990003800406795429193489484117618056806494585639994525405826105967262879238765609469838621034408528894744446238923521) := by simp only [q11EdgeS005G015082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (406787823039 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (956543636927 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-142967990849 : Int) * 1 < (0 : Int) * 956543636927 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G015082P08LogY) = N3.frac (142967990849) (956543636927) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142967990849) (956543636927))
  have hInt18 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-142967990849 : Int) * (2238807660843233554988389128994154649666642971434466863151994360308135765749100409427997353494390640607782305980058199562092 : Int) * (2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695 : Int) = (-320077833168106510513149755295287382528031413240593026894308065000633162977866994965084078958782259279244668519541078651480584863296108 : Int) * 956543636927 * 2222036095805920385146887769424687708018109350984112416402457663075303169700244245678000315055147412290211892770371670603785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogH0) = N3.frac (-320077833168106510513149755295287382528031413240593026894308065000633162977866994965084078958782259279244668519541078651480584863296108) (2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-320077833168106510513149755295287382528031413240593026894308065000633162977866994965084078958782259279244668519541078651480584863296108 : Int) * (2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695 : Int) = (-640155666336213021026299510590574765056062826481186053788616130001266325955733989930168157917564518558489337039082157302961169726592216 : Int) * 1 * 2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogH0)) = N3.frac (-640155666336213021026299510590574765056062826481186053788616130001266325955733989930168157917564518558489337039082157302961169726592216) (2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (586755872263238472597260888990003800406795429193489484117618056806494585639994525405826105967262879238765609469838621034408528894744446238923521 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (561257596042952371301292358492751446988667901926020341527995379493970818022014231240058204036847731706530457288371186876019617037286620181614531166744459967 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (142967990849 : Int) * (72923208417751048255580873268435750055307638341360558593725101941379413955413617084188134596901934202998653566729256887292008496044801 : Int) * (561257596042952371301292358492751446988667901926020341527995379493970818022014231240058204036847731706530457288371186876019617037286620181614531166744459967 : Int) = (10425684593748751636164043702621151034451673682267437879237218683176724188814556901302199289644256032884711611487469609522934095053363362062026049 : Int) * 956543636927 * 586755872263238472597260888990003800406795429193489484117618056806494585639994525405826105967262879238765609469838621034408528894744446238923521 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G015082P08LogY) * q11EdgeS005G015082P08LogP6) = N3.frac (10425684593748751636164043702621151034451673682267437879237218683176724188814556901302199289644256032884711611487469609522934095053363362062026049) (561257596042952371301292358492751446988667901926020341527995379493970818022014231240058204036847731706530457288371186876019617037286620181614531166744459967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (956543636927 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-142967990849 : Int) * (-142967990849 : Int) * (914975729345532398003329 : Int) = (20439846407399747740801 : Int) * 956543636927 * 956543636927 := by decide +kernel
  have hBridge37 : (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) = N3.frac (20439846407399747740801) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G015082P08LogY ^ 2) = (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogY) := pow_two q11EdgeS005G015082P08LogY
  have hBridge39 : (q11EdgeS005G015082P08LogY ^ 2) = N3.frac (20439846407399747740801) (914975729345532398003329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 914975729345532398003329 - (20439846407399747740801 : Int) * 1) * (914975729345532398003329 : Int) = (894535882938132650262528 : Int) * 1 * 914975729345532398003329 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G015082P08LogY ^ 2)) = N3.frac (894535882938132650262528) (914975729345532398003329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (561257596042952371301292358492751446988667901926020341527995379493970818022014231240058204036847731706530457288371186876019617037286620181614531166744459967 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (914975729345532398003329 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (548719537720563741534917559398254959987653041673760177953526856290021554561891823860917688029379894383054967143751340397836645834567389866406936064445906944 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (894535882938132650262528 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (10425684593748751636164043702621151034451673682267437879237218683176724188814556901302199289644256032884711611487469609522934095053363362062026049 : Int) * 914975729345532398003329 * (548719537720563741534917559398254959987653041673760177953526856290021554561891823860917688029379894383054967143751340397836645834567389866406936064445906944 : Int) = (10425684593748751636164043702621151034451673682267437879237218683176724188814556901302199289644256032884711611487469609522934095053363362062026049 : Int) * 561257596042952371301292358492751446988667901926020341527995379493970818022014231240058204036847731706530457288371186876019617037286620181614531166744459967 * (894535882938132650262528 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G015082P08LogY) * q11EdgeS005G015082P08LogP6) / ((1 : Rat) - (q11EdgeS005G015082P08LogY ^ 2))) = N3.frac (10425684593748751636164043702621151034451673682267437879237218683176724188814556901302199289644256032884711611487469609522934095053363362062026049) (548719537720563741534917559398254959987653041673760177953526856290021554561891823860917688029379894383054967143751340397836645834567389866406936064445906944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (548719537720563741534917559398254959987653041673760177953526856290021554561891823860917688029379894383054967143751340397836645834567389866406936064445906944 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (274359768860281870767458779699127479993826520836880088976763428145010777280945911930458844014689947191527483571875670198918322917283694933203468032222953472 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (10425684593748751636164043702621151034451673682267437879237218683176724188814556901302199289644256032884711611487469609522934095053363362062026049 : Int) * (274359768860281870767458779699127479993826520836880088976763428145010777280945911930458844014689947191527483571875670198918322917283694933203468032222953472 : Int) = (10425684593748751636164043702621151034451673682267437879237218683176724188814556901302199289644256032884711611487469609522934095053363362062026049 : Int) * 1 * 548719537720563741534917559398254959987653041673760177953526856290021554561891823860917688029379894383054967143751340397836645834567389866406936064445906944 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G015082P08LogY) * q11EdgeS005G015082P08LogP6) / ((1 : Rat) - (q11EdgeS005G015082P08LogY ^ 2)))) = N3.frac (10425684593748751636164043702621151034451673682267437879237218683176724188814556901302199289644256032884711611487469609522934095053363362062026049) (274359768860281870767458779699127479993826520836880088976763428145010777280945911930458844014689947191527483571875670198918322917283694933203468032222953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G015082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G015082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G015082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G015082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((813575646079 : Int) * 549755813888 - (406787823039 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G015082P08LogUp - q11EdgeS005G015082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (813575646078 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (406787823039 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (813575646078 : Int) = (1 : Int) * 1099511627776 * (406787823039 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082P08LogUp - q11EdgeS005G015082P08LogDown) / q11EdgeS005G015082P08LogDown) = N3.frac (1) (813575646078) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (274359768860281870767458779699127479993826520836880088976763428145010777280945911930458844014689947191527483571875670198918322917283694933203468032222953472 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-640155666336213021026299510590574765056062826481186053788616130001266325955733989930168157917564518558489337039082157302961169726592216 : Int) * 274359768860281870767458779699127479993826520836880088976763428145010777280945911930458844014689947191527483571875670198918322917283694933203468032222953472 - (10425684593748751636164043702621151034451673682267437879237218683176724188814556901302199289644256032884711611487469609522934095053363362062026049 : Int) * 2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695) * (316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160 : Int) = (-95440369046027158229815054315457728792260640647334141923989304234572193613329498894939321260982833803178131917795639533735943673277129277958973521754173633603 : Int) * 2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695 * 274359768860281870767458779699127479993826520836880088976763428145010777280945911930458844014689947191527483571875670198918322917283694933203468032222953472 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082P08LogY) * q11EdgeS005G015082P08LogP6) / ((1 : Rat) - (q11EdgeS005G015082P08LogY ^ 2))))) = N3.frac (-95440369046027158229815054315457728792260640647334141923989304234572193613329498894939321260982833803178131917795639533735943673277129277958973521754173633603) (316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G015082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (30220559409487300943032731108903144778525317341479921604934860182522530342053654506652828677841843510266708710242881687140528008409754528794289167138816000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-95440369046027158229815054315457728792260640647334141923989304234572193613329498894939321260982833803178131917795639533735943673277129277958973521754173633603 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160) * (30220559409487300943032731108903144778525317341479921604934860182522530342053654506652828677841843510266708710242881687140528008409754528794289167138816000000000000000000000 : Int) = (11845392678877431127055558171547209852647143711855204414246071084593711197880484178268791657898420876428926284992012096293992279487131495768751942194368697236574685791108397 : Int) * 316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082P08LogY) * q11EdgeS005G015082P08LogP6) / ((1 : Rat) - (q11EdgeS005G015082P08LogY ^ 2))))) + ((q11EdgeS005G015082P08LogK : Rat) * L2.lo)) = N3.frac (11845392678877431127055558171547209852647143711855204414246071084593711197880484178268791657898420876428926284992012096293992279487131495768751942194368697236574685791108397) (30220559409487300943032731108903144778525317341479921604934860182522530342053654506652828677841843510266708710242881687140528008409754528794289167138816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (274359768860281870767458779699127479993826520836880088976763428145010777280945911930458844014689947191527483571875670198918322917283694933203468032222953472 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-640155666336213021026299510590574765056062826481186053788616130001266325955733989930168157917564518558489337039082157302961169726592216 : Int) * 274359768860281870767458779699127479993826520836880088976763428145010777280945911930458844014689947191527483571875670198918322917283694933203468032222953472 + (10425684593748751636164043702621151034451673682267437879237218683176724188814556901302199289644256032884711611487469609522934095053363362062026049 : Int) * 2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695) * (316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160 : Int) = (-95440369021943826818255438035918787839205781757750775717951522733534218455191266018777694818974753444099900481831955711199888875279151518385704155390893460413 : Int) * 2125474488465266896347012618080585370648834177768730437380625102379191689418202699161038122315502538324192022314039855468873357911968695 * 274359768860281870767458779699127479993826520836880088976763428145010777280945911930458844014689947191527483571875670198918322917283694933203468032222953472 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082P08LogY) * q11EdgeS005G015082P08LogP6) / ((1 : Rat) - (q11EdgeS005G015082P08LogY ^ 2))))) = N3.frac (-95440369021943826818255438035918787839205781757750775717951522733534218455191266018777694818974753444099900481831955711199888875279151518385704155390893460413) (316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (813575646078 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-95440369021943826818255438035918787839205781757750775717951522733534218455191266018777694818974753444099900481831955711199888875279151518385704155390893460413 : Int) * 813575646078 + (1 : Int) * 316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160) * (316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160 : Int) = (-95440369021554329499153970279045322620562349119479937057938989507721330531191040734640471571614941801529049017473240345590804995988298064809272863998859381693 : Int) * 316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160 * 813575646078 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082P08LogY) * q11EdgeS005G015082P08LogP6) / ((1 : Rat) - (q11EdgeS005G015082P08LogY ^ 2))))) + ((q11EdgeS005G015082P08LogUp - q11EdgeS005G015082P08LogDown) / q11EdgeS005G015082P08LogDown)) = N3.frac (-95440369021554329499153970279045322620562349119479937057938989507721330531191040734640471571614941801529049017473240345590804995988298064809272863998859381693) (316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G015082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (30220559409487300943032731108903144778525317341479921604934860182522530342053654506652828677841843510266708710242881687140528008409754528794289167138816000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-95440369021554329499153970279045322620562349119479937057938989507721330531191040734640471571614941801529049017473240345590804995988298064809272863998859381693 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160) * (30220559409487300943032731108903144778525317341479921604934860182522530342053654506652828677841843510266708710242881687140528008409754528794289167138816000000000000000000000 : Int) = (11845392681211341948109823152764215747540285116808846029679114026489907523650539941494951434312088987269605726936073955153183498894627720384750336275939982442210710798090963 : Int) * 316885533033625560736414890552492239392869631566596502768161759507487447759492528279679964836966889006214243525516399079750662969462667647850005577217511260160 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082P08LogY) * q11EdgeS005G015082P08LogP6) / ((1 : Rat) - (q11EdgeS005G015082P08LogY ^ 2))))) + ((q11EdgeS005G015082P08LogUp - q11EdgeS005G015082P08LogDown) / q11EdgeS005G015082P08LogDown)) + ((q11EdgeS005G015082P08LogK : Rat) * L2.hi)) = N3.frac (11845392681211341948109823152764215747540285116808846029679114026489907523650539941494951434312088987269605726936073955153183498894627720384750336275939982442210710798090963) (30220559409487300943032731108903144778525317341479921604934860182522530342053654506652828677841843510266708710242881687140528008409754528794289167138816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30220559409487300943032731108903144778525317341479921604934860182522530342053654506652828677841843510266708710242881687140528008409754528794289167138816000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (430969751734 : Int) * 30220559409487300943032731108903144778525317341479921604934860182522530342053654506652828677841843510266708710242881687140528008409754528794289167138816000000000000000000000 ≤ (11845392678877431127055558171547209852647143711855204414246071084593711197880484178268791657898420876428926284992012096293992279487131495768751942194368697236574685791108397 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (11845392678877431127055558171547209852647143711855204414246071084593711197880484178268791657898420876428926284992012096293992279487131495768751942194368697236574685791108397 : Int) * 1099511627776 < ((430969751734 : Int)+1) * 30220559409487300943032731108903144778525317341479921604934860182522530342053654506652828677841843510266708710242881687140528008409754528794289167138816000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082P08LogY) * q11EdgeS005G015082P08LogP6) / ((1 : Rat) - (q11EdgeS005G015082P08LogY ^ 2))))) + ((q11EdgeS005G015082P08LogK : Rat) * L2.lo))) = N3.frac (430969751734) 1099511627776 := root129_rdn_cert (430969751734 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30220559409487300943032731108903144778525317341479921604934860182522530342053654506652828677841843510266708710242881687140528008409754528794289167138816000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((430969751820 : Int)-1) * 30220559409487300943032731108903144778525317341479921604934860182522530342053654506652828677841843510266708710242881687140528008409754528794289167138816000000000000000000000 < (11845392681211341948109823152764215747540285116808846029679114026489907523650539941494951434312088987269605726936073955153183498894627720384750336275939982442210710798090963 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (11845392681211341948109823152764215747540285116808846029679114026489907523650539941494951434312088987269605726936073955153183498894627720384750336275939982442210710798090963 : Int) * 1099511627776 ≤ (430969751820 : Int) * 30220559409487300943032731108903144778525317341479921604934860182522530342053654506652828677841843510266708710242881687140528008409754528794289167138816000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082P08LogY) * q11EdgeS005G015082P08LogP6) / ((1 : Rat) - (q11EdgeS005G015082P08LogY ^ 2))))) + ((q11EdgeS005G015082P08LogUp - q11EdgeS005G015082P08LogDown) / q11EdgeS005G015082P08LogDown)) + ((q11EdgeS005G015082P08LogK : Rat) * L2.hi))) = N3.frac (430969751820) 1099511627776 := root129_rup_cert (430969751820 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G015082P08LogPositive.lo = N3.frac (215484875867) (549755813888) := by simp only [q11EdgeS005G015082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G015082P08LogPositive.hi = N3.frac (107742437955) (274877906944) := by simp only [q11EdgeS005G015082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (430969751734 : Int) * 549755813888 = (215484875867 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082P08LogY) * q11EdgeS005G015082P08LogP6) / ((1 : Rat) - (q11EdgeS005G015082P08LogY ^ 2))))) + ((q11EdgeS005G015082P08LogK : Rat) * L2.lo))) = q11EdgeS005G015082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (430969751820 : Int) * 274877906944 = (107742437955 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G015082P08LogY * q11EdgeS005G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082P08LogY) * q11EdgeS005G015082P08LogP6) / ((1 : Rat) - (q11EdgeS005G015082P08LogY ^ 2))))) + ((q11EdgeS005G015082P08LogUp - q11EdgeS005G015082P08LogDown) / q11EdgeS005G015082P08LogDown)) + ((q11EdgeS005G015082P08LogK : Rat) * L2.hi))) = q11EdgeS005G015082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G015082P08LogValue : QI := ⟨((215484875867 : Rat) / 549755813888), ((107742437955 : Rat) / 274877906944)⟩
theorem q11EdgeS005G015082P08LogValue_exact : logI q11EdgeS005G015082P08LogArgument = q11EdgeS005G015082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082P08LogArgument q11EdgeS005G015082P08LogK q11EdgeS005G015082P08LogPositive q11EdgeS005G015082P08LogValue q11EdgeS005G015082P08LogK_exact q11EdgeS005G015082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P08LogArgument = N3.frac (225738552839303888675572799660875841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (152537852429968186100652546025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 152537852429968186100652546025000000 < (225738552839303888675572799660875841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P08LogPositive.lo = N3.frac (215484875867) (549755813888) := by simp only [q11EdgeS005G015082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082P08LogPositive.hi = N3.frac (107742437955) (274877906944) := by simp only [q11EdgeS005G015082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082P08LogValue.lo = N3.frac (215484875867) (549755813888) := by simp only [q11EdgeS005G015082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082P08LogValue.hi = N3.frac (107742437955) (274877906944) := by simp only [q11EdgeS005G015082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (215484875867 : Int) * 549755813888 = (215484875867 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082P08LogPositive.lo = q11EdgeS005G015082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (107742437955 : Int) * 274877906944 = (107742437955 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082P08LogPositive.hi = q11EdgeS005G015082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082P08AtanMagnitude : Rat := ((227288436391218721 : Rat) / 417227179750000000)
def q11EdgeS005G015082P08AtanReduced : Rat := ((227288436391218721 : Rat) / 417227179750000000)
def q11EdgeS005G015082P08AtanRatio : Rat := ((37349693032437442 : Rat) / 1061742795891218721)
def q11EdgeS005G015082P08AtanDown : Rat := ((38678314505 : Rat) / 1099511627776)
def q11EdgeS005G015082P08AtanUp : Rat := ((19339157253 : Rat) / 549755813888)
def q11EdgeS005G015082P08AtanIndex : Nat := 2
theorem q11EdgeS005G015082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082P08AtanArgument = q11EdgeS005G015082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082P08AtanArgument = N3.frac (-227288436391218721) (417227179750000000) := by simp only [q11EdgeS005G015082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-227288436391218721 : Int) * 1 < (0 : Int) * 417227179750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G015082P08AtanArgument) = N3.frac (227288436391218721) (417227179750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-227288436391218721) (417227179750000000))
  have hBridge8 : q11EdgeS005G015082P08AtanMagnitude = N3.frac (227288436391218721) (417227179750000000) := by simp only [q11EdgeS005G015082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (227288436391218721 : Int) * 417227179750000000 = (227288436391218721 : Int) * 417227179750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G015082P08AtanArgument) = q11EdgeS005G015082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G015082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082P08AtanMagnitude = q11EdgeS005G015082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G015082P08AtanMagnitude = N3.frac (227288436391218721) (417227179750000000) := by simp only [q11EdgeS005G015082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (227288436391218721 : Int) * 1 ≤ (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082P08AtanReduced = N3.frac (227288436391218721) (417227179750000000) := by simp only [q11EdgeS005G015082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (227288436391218721 : Int) * 417227179750000000 = (227288436391218721 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082P08AtanMagnitude = q11EdgeS005G015082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082P08AtanIndex_exact : atIdx q11EdgeS005G015082P08AtanReduced = q11EdgeS005G015082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G015082P08AtanReduced = N3.frac (227288436391218721) (417227179750000000) := by simp only [q11EdgeS005G015082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 417227179750000000 ≤ (227288436391218721 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 417227179750000000 ≤ (227288436391218721 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (227288436391218721 : Int) * 8 < (5 : Int) * 417227179750000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G015082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G015082P08AtanIndex]
theorem q11EdgeS005G015082P08AtanRatio_exact : (q11EdgeS005G015082P08AtanReduced - (q11EdgeS005G015082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082P08AtanReduced * ((q11EdgeS005G015082P08AtanIndex : Rat) / 4)) = q11EdgeS005G015082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G015082P08AtanReduced = N3.frac (227288436391218721) (417227179750000000) := by simp only [q11EdgeS005G015082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G015082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G015082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G015082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((227288436391218721 : Int) * 2 - (1 : Int) * 417227179750000000) * (417227179750000000 : Int) = (18674846516218721 : Int) * 417227179750000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082P08AtanReduced - ((q11EdgeS005G015082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (18674846516218721) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (834454359500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (227288436391218721 : Int) * (1 : Int) * (834454359500000000 : Int) = (227288436391218721 : Int) * 417227179750000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082P08AtanReduced * ((q11EdgeS005G015082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (227288436391218721) (834454359500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (834454359500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (834454359500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 834454359500000000 + (227288436391218721 : Int) * 1) * (834454359500000000 : Int) = (1061742795891218721 : Int) * 1 * 834454359500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082P08AtanReduced * ((q11EdgeS005G015082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1061742795891218721) (834454359500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (834454359500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1061742795891218721 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1061742795891218721 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (18674846516218721 : Int) * 834454359500000000 * (1061742795891218721 : Int) = (37349693032437442 : Int) * 417227179750000000 * (1061742795891218721 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082P08AtanReduced - ((q11EdgeS005G015082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P08AtanReduced * ((q11EdgeS005G015082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37349693032437442) (1061742795891218721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082P08AtanRatio = N3.frac (37349693032437442) (1061742795891218721) := by simp only [q11EdgeS005G015082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1061742795891218721 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1061742795891218721 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (37349693032437442 : Int) * 1061742795891218721 = (37349693032437442 : Int) * 1061742795891218721 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082P08AtanReduced - ((q11EdgeS005G015082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082P08AtanReduced * ((q11EdgeS005G015082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082P08AtanDown_exact : rdn q11EdgeS005G015082P08AtanRatio = q11EdgeS005G015082P08AtanDown := by
  have hBridge1 : q11EdgeS005G015082P08AtanRatio = N3.frac (37349693032437442) (1061742795891218721) := by simp only [q11EdgeS005G015082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1061742795891218721 : Nat) := by decide +kernel
  have hInt3 : (38678314505 : Int) * 1061742795891218721 ≤ (37349693032437442 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (37349693032437442 : Int) * 1099511627776 < ((38678314505 : Int)+1) * 1061742795891218721 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082P08AtanRatio) = N3.frac (38678314505) 1099511627776 := root129_rdn_cert (38678314505 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38678314505 : Int) * 1099511627776 = (38678314505 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082P08AtanRatio) = q11EdgeS005G015082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082P08AtanUp_exact : rup q11EdgeS005G015082P08AtanRatio = q11EdgeS005G015082P08AtanUp := by
  have hBridge1 : q11EdgeS005G015082P08AtanRatio = N3.frac (37349693032437442) (1061742795891218721) := by simp only [q11EdgeS005G015082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1061742795891218721 : Nat) := by decide +kernel
  have hInt3 : ((38678314506 : Int)-1) * 1061742795891218721 < (37349693032437442 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (37349693032437442 : Int) * 1099511627776 ≤ (38678314506 : Int) * 1061742795891218721 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082P08AtanRatio) = N3.frac (38678314506) 1099511627776 := root129_rup_cert (38678314506 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082P08AtanUp = N3.frac (19339157253) (549755813888) := by simp only [q11EdgeS005G015082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38678314506 : Int) * 549755813888 = (19339157253 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082P08AtanRatio) = q11EdgeS005G015082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082P08AtanH0 : Rat := ((1788761561312340842190999854352726644450455113203710975332590191834953679731466594849942587765060862709748467823294098899793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G015082P08AtanH1 : Rat := ((493046977900571212899274077300182357330174380091193015041676530460712639775366616128477326873102591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G015082P08AtanH2 : Rat := ((1223343776624519411230294379102254108765961738816709572671495975913405579893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G015082P08AtanH3 : Rat := ((144549543391766019228929486780211041830759902615199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G015082P08AtanH4 : Rat := ((13284719907644391681212711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G015082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082P08AtanP1 : Rat := ((1496012012947693395025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G015082P08AtanP2 : Rat := ((2238051942883809550199044851574010694750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G015082P08AtanP3 : Rat := ((3348152592155104051411942950615128086263821754871378751990640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G015082P08AtanP4 : Rat := ((5008876499045994725143356954243670765669316194511094434685077548251845190930937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G015082P08AtanP5 : Rat := ((7493339413944193823944935340251615522207162175850221222401657804171354265205310969515002057373818369140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G015082P08AtanP6 : Rat := ((11210125780354942527553253366480736834884724419485481065372465779909022355678016187034244273396492031963078882986087597900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G015082P08AtanH6_exact : hsum (-q11EdgeS005G015082P08AtanDown ^ 2) 6 0 = q11EdgeS005G015082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge8 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (-1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082P08AtanH5_exact : hsum (-q11EdgeS005G015082P08AtanDown ^ 2) 5 1 = q11EdgeS005G015082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge8 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (-1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1496012012947693395025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH6)) = q11EdgeS005G015082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P08AtanDown ^ 2) 5 0 q11EdgeS005G015082P08AtanH6 q11EdgeS005G015082P08AtanH5 q11EdgeS005G015082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_209ae7f9acb01e9f : q11EdgeS005G015082P08AtanH4 = N3.frac (13284719907644391681212711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanH4_exact : hsum (-q11EdgeS005G015082P08AtanDown ^ 2) 4 2 = q11EdgeS005G015082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge8 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (-1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P08AtanH4 = N3.frac (13284719907644391681212711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_209ae7f9acb01e9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1496012012947693395025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1496012012947693395025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH5) = N3.frac (-1496012012947693395025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1496012012947693395025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284719907644391681212711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH5)) = N3.frac (13284719907644391681212711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284719907644391681212711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284719907644391681212711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH5)) = q11EdgeS005G015082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P08AtanDown ^ 2) 4 1 q11EdgeS005G015082P08AtanH5 q11EdgeS005G015082P08AtanH4 q11EdgeS005G015082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c2a5c8eee079f550 : q11EdgeS005G015082P08AtanH3 = N3.frac (144549543391766019228929486780211041830759902615199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanH3_exact : hsum (-q11EdgeS005G015082P08AtanDown ^ 2) 3 3 = q11EdgeS005G015082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge8 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (-1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P08AtanH3 = N3.frac (144549543391766019228929486780211041830759902615199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2a5c8eee079f550
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P08AtanH4 = N3.frac (13284719907644391681212711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_209ae7f9acb01e9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1496012012947693395025 : Int) * (13284719907644391681212711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-19874100570481381890758808385853873596774162775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH4) = N3.frac (-19874100570481381890758808385853873596774162775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-19874100570481381890758808385853873596774162775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144549543391766019228929486780211041830759902615199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH4)) = N3.frac (144549543391766019228929486780211041830759902615199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144549543391766019228929486780211041830759902615199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144549543391766019228929486780211041830759902615199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH4)) = q11EdgeS005G015082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P08AtanDown ^ 2) 3 2 q11EdgeS005G015082P08AtanH4 q11EdgeS005G015082P08AtanH3 q11EdgeS005G015082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1eececda873cdea5 : q11EdgeS005G015082P08AtanH2 = N3.frac (1223343776624519411230294379102254108765961738816709572671495975913405579893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanH2_exact : hsum (-q11EdgeS005G015082P08AtanDown ^ 2) 2 4 = q11EdgeS005G015082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge8 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (-1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P08AtanH2 = N3.frac (1223343776624519411230294379102254108765961738816709572671495975913405579893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1eececda873cdea5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P08AtanH3 = N3.frac (144549543391766019228929486780211041830759902615199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2a5c8eee079f550
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1496012012947693395025 : Int) * (144549543391766019228929486780211041830759902615199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-216247853380185834186157782517684540496920343618873061355424316475984975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH3) = N3.frac (-216247853380185834186157782517684540496920343618873061355424316475984975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-216247853380185834186157782517684540496920343618873061355424316475984975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223343776624519411230294379102254108765961738816709572671495975913405579893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH3)) = N3.frac (1223343776624519411230294379102254108765961738816709572671495975913405579893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223343776624519411230294379102254108765961738816709572671495975913405579893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223343776624519411230294379102254108765961738816709572671495975913405579893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH3)) = q11EdgeS005G015082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P08AtanDown ^ 2) 2 3 q11EdgeS005G015082P08AtanH3 q11EdgeS005G015082P08AtanH2 q11EdgeS005G015082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a9591876fdbf777c : q11EdgeS005G015082P08AtanH1 = N3.frac (493046977900571212899274077300182357330174380091193015041676530460712639775366616128477326873102591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanH1_exact : hsum (-q11EdgeS005G015082P08AtanDown ^ 2) 1 5 = q11EdgeS005G015082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge8 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (-1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P08AtanH1 = N3.frac (493046977900571212899274077300182357330174380091193015041676530460712639775366616128477326873102591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9591876fdbf777c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P08AtanH2 = N3.frac (1223343776624519411230294379102254108765961738816709572671495975913405579893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1eececda873cdea5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1496012012947693395025 : Int) * (1223343776624519411230294379102254108765961738816709572671495975913405579893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-366027397159016133975936824984181143050364573193774816090080946220116879961350926826915209246465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH2) = N3.frac (-366027397159016133975936824984181143050364573193774816090080946220116879961350926826915209246465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-366027397159016133975936824984181143050364573193774816090080946220116879961350926826915209246465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493046977900571212899274077300182357330174380091193015041676530460712639775366616128477326873102591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH2)) = N3.frac (493046977900571212899274077300182357330174380091193015041676530460712639775366616128477326873102591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493046977900571212899274077300182357330174380091193015041676530460712639775366616128477326873102591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493046977900571212899274077300182357330174380091193015041676530460712639775366616128477326873102591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH2)) = q11EdgeS005G015082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P08AtanDown ^ 2) 1 4 q11EdgeS005G015082P08AtanH2 q11EdgeS005G015082P08AtanH1 q11EdgeS005G015082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1b6d86484882bb7b : q11EdgeS005G015082P08AtanH0 = N3.frac (1788761561312340842190999854352726644450455113203710975332590191834953679731466594849942587765060862709748467823294098899793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanH0_exact : hsum (-q11EdgeS005G015082P08AtanDown ^ 2) 0 6 = q11EdgeS005G015082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge8 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (-1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082P08AtanH0 = N3.frac (1788761561312340842190999854352726644450455113203710975332590191834953679731466594849942587765060862709748467823294098899793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b6d86484882bb7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082P08AtanH1 = N3.frac (493046977900571212899274077300182357330174380091193015041676530460712639775366616128477326873102591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9591876fdbf777c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1496012012947693395025 : Int) * (493046977900571212899274077300182357330174380091193015041676530460712639775366616128477326873102591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-737604201886810440552131845360584460031001226940919059056742247715122326204353028401642058074654475332430353819914009775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH1) = N3.frac (-737604201886810440552131845360584460031001226940919059056742247715122326204353028401642058074654475332430353819914009775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-737604201886810440552131845360584460031001226940919059056742247715122326204353028401642058074654475332430353819914009775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788761561312340842190999854352726644450455113203710975332590191834953679731466594849942587765060862709748467823294098899793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH1)) = N3.frac (1788761561312340842190999854352726644450455113203710975332590191834953679731466594849942587765060862709748467823294098899793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788761561312340842190999854352726644450455113203710975332590191834953679731466594849942587765060862709748467823294098899793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788761561312340842190999854352726644450455113203710975332590191834953679731466594849942587765060862709748467823294098899793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082P08AtanDown ^ 2)) * q11EdgeS005G015082P08AtanH1)) = q11EdgeS005G015082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082P08AtanDown ^ 2) 0 5 q11EdgeS005G015082P08AtanH1 q11EdgeS005G015082P08AtanH0 q11EdgeS005G015082P08AtanH1_exact hBridge33
theorem q11EdgeS005G015082P08AtanP0_exact : (q11EdgeS005G015082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G015082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8659d31b74550591 : q11EdgeS005G015082P08AtanP1 = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanP1_exact : (q11EdgeS005G015082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G015082P08AtanP1 = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8659d31b74550591
  have hBridge2 : q11EdgeS005G015082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge10 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1496012012947693395025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P08AtanP0 * (q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1496012012947693395025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1496012012947693395025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P08AtanP0 * (q11EdgeS005G015082P08AtanDown ^ 2)) = q11EdgeS005G015082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P08AtanDown ^ 2) 0 q11EdgeS005G015082P08AtanP0 q11EdgeS005G015082P08AtanP1 q11EdgeS005G015082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_de91a74768fa77ed : q11EdgeS005G015082P08AtanP2 = N3.frac (2238051942883809550199044851574010694750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanP2_exact : (q11EdgeS005G015082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G015082P08AtanP2 = N3.frac (2238051942883809550199044851574010694750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_de91a74768fa77ed
  have hBridge2 : q11EdgeS005G015082P08AtanP1 = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8659d31b74550591
  have hBridge3 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge10 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1496012012947693395025 : Int) * (1496012012947693395025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2238051942883809550199044851574010694750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P08AtanP1 * (q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (2238051942883809550199044851574010694750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2238051942883809550199044851574010694750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2238051942883809550199044851574010694750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P08AtanP1 * (q11EdgeS005G015082P08AtanDown ^ 2)) = q11EdgeS005G015082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P08AtanDown ^ 2) 1 q11EdgeS005G015082P08AtanP1 q11EdgeS005G015082P08AtanP2 q11EdgeS005G015082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_09251539a2855132 : q11EdgeS005G015082P08AtanP3 = N3.frac (3348152592155104051411942950615128086263821754871378751990640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanP3_exact : (q11EdgeS005G015082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G015082P08AtanP3 = N3.frac (3348152592155104051411942950615128086263821754871378751990640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09251539a2855132
  have hBridge2 : q11EdgeS005G015082P08AtanP2 = N3.frac (2238051942883809550199044851574010694750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_de91a74768fa77ed
  have hBridge3 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge10 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2238051942883809550199044851574010694750625 : Int) * (1496012012947693395025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3348152592155104051411942950615128086263821754871378751990640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P08AtanP2 * (q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (3348152592155104051411942950615128086263821754871378751990640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3348152592155104051411942950615128086263821754871378751990640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3348152592155104051411942950615128086263821754871378751990640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P08AtanP2 * (q11EdgeS005G015082P08AtanDown ^ 2)) = q11EdgeS005G015082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P08AtanDown ^ 2) 2 q11EdgeS005G015082P08AtanP2 q11EdgeS005G015082P08AtanP3 q11EdgeS005G015082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_463a86b624dc0b3d : q11EdgeS005G015082P08AtanP4 = N3.frac (5008876499045994725143356954243670765669316194511094434685077548251845190930937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanP4_exact : (q11EdgeS005G015082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G015082P08AtanP4 = N3.frac (5008876499045994725143356954243670765669316194511094434685077548251845190930937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_463a86b624dc0b3d
  have hBridge2 : q11EdgeS005G015082P08AtanP3 = N3.frac (3348152592155104051411942950615128086263821754871378751990640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09251539a2855132
  have hBridge3 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge10 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3348152592155104051411942950615128086263821754871378751990640625 : Int) * (1496012012947693395025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5008876499045994725143356954243670765669316194511094434685077548251845190930937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P08AtanP3 * (q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (5008876499045994725143356954243670765669316194511094434685077548251845190930937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5008876499045994725143356954243670765669316194511094434685077548251845190930937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5008876499045994725143356954243670765669316194511094434685077548251845190930937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P08AtanP3 * (q11EdgeS005G015082P08AtanDown ^ 2)) = q11EdgeS005G015082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P08AtanDown ^ 2) 3 q11EdgeS005G015082P08AtanP3 q11EdgeS005G015082P08AtanP4 q11EdgeS005G015082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c56ad57edecff6af : q11EdgeS005G015082P08AtanP5 = N3.frac (7493339413944193823944935340251615522207162175850221222401657804171354265205310969515002057373818369140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanP5_exact : (q11EdgeS005G015082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G015082P08AtanP5 = N3.frac (7493339413944193823944935340251615522207162175850221222401657804171354265205310969515002057373818369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c56ad57edecff6af
  have hBridge2 : q11EdgeS005G015082P08AtanP4 = N3.frac (5008876499045994725143356954243670765669316194511094434685077548251845190930937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_463a86b624dc0b3d
  have hBridge3 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge10 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5008876499045994725143356954243670765669316194511094434685077548251845190930937890625 : Int) * (1496012012947693395025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7493339413944193823944935340251615522207162175850221222401657804171354265205310969515002057373818369140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P08AtanP4 * (q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (7493339413944193823944935340251615522207162175850221222401657804171354265205310969515002057373818369140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7493339413944193823944935340251615522207162175850221222401657804171354265205310969515002057373818369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7493339413944193823944935340251615522207162175850221222401657804171354265205310969515002057373818369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P08AtanP4 * (q11EdgeS005G015082P08AtanDown ^ 2)) = q11EdgeS005G015082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P08AtanDown ^ 2) 4 q11EdgeS005G015082P08AtanP4 q11EdgeS005G015082P08AtanP5 q11EdgeS005G015082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f170c5b4614f5061 : q11EdgeS005G015082P08AtanP6 = N3.frac (11210125780354942527553253366480736834884724419485481065372465779909022355678016187034244273396492031963078882986087597900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanP6_exact : (q11EdgeS005G015082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G015082P08AtanP6 = N3.frac (11210125780354942527553253366480736834884724419485481065372465779909022355678016187034244273396492031963078882986087597900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f170c5b4614f5061
  have hBridge2 : q11EdgeS005G015082P08AtanP5 = N3.frac (7493339413944193823944935340251615522207162175850221222401657804171354265205310969515002057373818369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c56ad57edecff6af
  have hBridge3 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38678314505 : Int) * (38678314505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1496012012947693395025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082P08AtanDown ^ 2) = (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanDown) := pow_two q11EdgeS005G015082P08AtanDown
  have hBridge10 : (q11EdgeS005G015082P08AtanDown ^ 2) = N3.frac (1496012012947693395025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7493339413944193823944935340251615522207162175850221222401657804171354265205310969515002057373818369140625 : Int) * (1496012012947693395025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11210125780354942527553253366480736834884724419485481065372465779909022355678016187034244273396492031963078882986087597900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082P08AtanP5 * (q11EdgeS005G015082P08AtanDown ^ 2)) = N3.frac (11210125780354942527553253366480736834884724419485481065372465779909022355678016187034244273396492031963078882986087597900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11210125780354942527553253366480736834884724419485481065372465779909022355678016187034244273396492031963078882986087597900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11210125780354942527553253366480736834884724419485481065372465779909022355678016187034244273396492031963078882986087597900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082P08AtanP5 * (q11EdgeS005G015082P08AtanDown ^ 2)) = q11EdgeS005G015082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082P08AtanDown ^ 2) 5 q11EdgeS005G015082P08AtanP5 q11EdgeS005G015082P08AtanP6 q11EdgeS005G015082P08AtanP5_exact hBridge19
def q11EdgeS005G015082P08AtanSeries : QI := ⟨((1087334078565529093530267500005501464847695948660621195591050065200089843377354787088388101274371664493721444882277915886940251476398460520966098284702240841795 : Rat) / (9009 * 2 ^ 520)), ((1087334078593652926821018310032441620701002029425853378811118932650898588308410154297517759612582033855096128901491463308541349673847896990245609197986081693629 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G015082P08AtanShifted : QI := ⟨((7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G015082P08AtanPositive : QI := ⟨((7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G015082P08AtanValue : QI := ⟨((-548448309183 : Rat) / 1099511627776), ((-548448309181 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_21a901511d7fc776 : q11EdgeS005G015082P08AtanSeries.lo = N3.frac (1087334078565529093530267500005501464847695948660621195591050065200089843377354787088388101274371664493721444882277915886940251476398460520966098284702240841795) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_869149f208efb182 : q11EdgeS005G015082P08AtanSeries.hi = N3.frac (1087334078593652926821018310032441620701002029425853378811118932650898588308410154297517759612582033855096128901491463308541349673847896990245609197986081693629) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanSeries_exact : atser q11EdgeS005G015082P08AtanRatio = q11EdgeS005G015082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082P08AtanRatio q11EdgeS005G015082P08AtanDown q11EdgeS005G015082P08AtanUp q11EdgeS005G015082P08AtanH0 q11EdgeS005G015082P08AtanP6 q11EdgeS005G015082P08AtanSeries
    q11EdgeS005G015082P08AtanDown_exact q11EdgeS005G015082P08AtanUp_exact q11EdgeS005G015082P08AtanH0_exact q11EdgeS005G015082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P08AtanDown = N3.frac (38678314505) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082P08AtanUp = N3.frac (19339157253) (549755813888) := by simp only [q11EdgeS005G015082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082P08AtanH0 = N3.frac (1788761561312340842190999854352726644450455113203710975332590191834953679731466594849942587765060862709748467823294098899793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b6d86484882bb7b
  have hBridge7 : q11EdgeS005G015082P08AtanP6 = N3.frac (11210125780354942527553253366480736834884724419485481065372465779909022355678016187034244273396492031963078882986087597900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f170c5b4614f5061
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38678314505 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G015082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (38678314505 : Int) * (1788761561312340842190999854352726644450455113203710975332590191834953679731466594849942587765060862709748467823294098899793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (69186282242893559632020065647063954358348015758878511237034220416070621476760708900507492690770589098354277767911241922356768133397465 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanH0) = N3.frac (69186282242893559632020065647063954358348015758878511237034220416070621476760708900507492690770589098354277767911241922356768133397465) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38678314505 : Int) * (11210125780354942527553253366480736834884724419485481065372465779909022355678016187034244273396492031963078882986087597900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (433588770573177017611904361844691964323809626517112986927698696402671276959990282596591403211424723375994477584259989651071286256103515625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanP6) = N3.frac (433588770573177017611904361844691964323809626517112986927698696402671276959990282596591403211424723375994477584259989651071286256103515625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (433588770573177017611904361844691964323809626517112986927698696402671276959990282596591403211424723375994477584259989651071286256103515625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (433588770573177017611904361844691964323809626517112986927698696402671276959990282596591403211424723375994477584259989651071286256103515625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanP6) / (13 : Rat)) = N3.frac (433588770573177017611904361844691964323809626517112986927698696402671276959990282596591403211424723375994477584259989651071286256103515625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((69186282242893559632020065647063954358348015758878511237034220416070621476760708900507492690770589098354277767911241922356768133397465 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (433588770573177017611904361844691964323809626517112986927698696402671276959990282596591403211424723375994477584259989651071286256103515625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1087334078565529093530267500005501464847695948660621195591050065200089843377354787088388101274371664493721444882277915886940251476398460520966098284702240841795 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanH0) - ((q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanP6) / (13 : Rat))) = N3.frac (1087334078565529093530267500005501464847695948660621195591050065200089843377354787088388101274371664493721444882277915886940251476398460520966098284702240841795) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((69186282242893559632020065647063954358348015758878511237034220416070621476760708900507492690770589098354277767911241922356768133397465 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (433588770573177017611904361844691964323809626517112986927698696402671276959990282596591403211424723375994477584259989651071286256103515625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1087334078565529094131221536019924811257795394177364258143850207552808443259145180302490491140918196172597129733312582486068597408182806177350901035661713498045 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanH0) + ((q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanP6) / (13 : Rat))) = N3.frac (1087334078565529094131221536019924811257795394177364258143850207552808443259145180302490491140918196172597129733312582486068597408182806177350901035661713498045) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((19339157253 : Int) * 1099511627776 - (38678314505 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G015082P08AtanUp - q11EdgeS005G015082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1087334078565529094131221536019924811257795394177364258143850207552808443259145180302490491140918196172597129733312582486068597408182806177350901035661713498045 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1087334078593652926821018310032441620701002029425853378811118932650898588308410154297517759612582033855096128901491463308541349673847896990245609197986081693629 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanH0) + ((q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P08AtanUp - q11EdgeS005G015082P08AtanDown)) = N3.frac (1087334078593652926821018310032441620701002029425853378811118932650898588308410154297517759612582033855096128901491463308541349673847896990245609197986081693629) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G015082P08AtanSeries.lo = N3.frac (1087334078565529093530267500005501464847695948660621195591050065200089843377354787088388101274371664493721444882277915886940251476398460520966098284702240841795) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21a901511d7fc776
  have hBridge52 : q11EdgeS005G015082P08AtanSeries.hi = N3.frac (1087334078593652926821018310032441620701002029425853378811118932650898588308410154297517759612582033855096128901491463308541349673847896990245609197986081693629) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_869149f208efb182
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1087334078565529093530267500005501464847695948660621195591050065200089843377354787088388101274371664493721444882277915886940251476398460520966098284702240841795 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1087334078565529093530267500005501464847695948660621195591050065200089843377354787088388101274371664493721444882277915886940251476398460520966098284702240841795 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanH0) - ((q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanP6) / (13 : Rat))) = q11EdgeS005G015082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1087334078593652926821018310032441620701002029425853378811118932650898588308410154297517759612582033855096128901491463308541349673847896990245609197986081693629 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1087334078593652926821018310032441620701002029425853378811118932650898588308410154297517759612582033855096128901491463308541349673847896990245609197986081693629 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanH0) + ((q11EdgeS005G015082P08AtanDown * q11EdgeS005G015082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G015082P08AtanUp - q11EdgeS005G015082P08AtanDown)) = q11EdgeS005G015082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4eef2145976d7112 : q11EdgeS005G015082P08AtanShifted.lo = N3.frac (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d4c749b27c79f6b : q11EdgeS005G015082P08AtanShifted.hi = N3.frac (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanShifted_exact : atanS q11EdgeS005G015082P08AtanReduced = q11EdgeS005G015082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082P08AtanReduced q11EdgeS005G015082P08AtanRatio q11EdgeS005G015082P08AtanIndex q11EdgeS005G015082P08AtanSeries q11EdgeS005G015082P08AtanShifted
    q11EdgeS005G015082P08AtanIndex_exact q11EdgeS005G015082P08AtanRatio_exact q11EdgeS005G015082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082P08AtanSeries.lo = N3.frac (1087334078565529093530267500005501464847695948660621195591050065200089843377354787088388101274371664493721444882277915886940251476398460520966098284702240841795) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21a901511d7fc776
  have hBridge9 : q11EdgeS005G015082P08AtanSeries.hi = N3.frac (1087334078593652926821018310032441620701002029425853378811118932650898588308410154297517759612582033855096128901491463308541349673847896990245609197986081693629) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_869149f208efb182
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1087334078565529093530267500005501464847695948660621195591050065200089843377354787088388101274371664493721444882277915886940251476398460520966098284702240841795 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G015082P08AtanSeries.lo) = N3.frac (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1087334078593652926821018310032441620701002029425853378811118932650898588308410154297517759612582033855096128901491463308541349673847896990245609197986081693629 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G015082P08AtanSeries.hi) = N3.frac (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082P08AtanShifted.lo = N3.frac (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eef2145976d7112
  have hBridge21 : q11EdgeS005G015082P08AtanShifted.hi = N3.frac (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d4c749b27c79f6b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G015082P08AtanSeries.lo) = q11EdgeS005G015082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G015082P08AtanSeries.hi) = q11EdgeS005G015082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0a2b45a13d4f8380 : q11EdgeS005G015082P08AtanPositive.lo = N3.frac (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aee7da69b1ac23fc : q11EdgeS005G015082P08AtanPositive.hi = N3.frac (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082P08AtanPositive_exact : atanP q11EdgeS005G015082P08AtanMagnitude = q11EdgeS005G015082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082P08AtanMagnitude q11EdgeS005G015082P08AtanReduced q11EdgeS005G015082P08AtanShifted q11EdgeS005G015082P08AtanPositive
    q11EdgeS005G015082P08AtanReduced_exact q11EdgeS005G015082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P08AtanMagnitude = N3.frac (227288436391218721) (417227179750000000) := by simp only [q11EdgeS005G015082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (227288436391218721 : Int) * 1 ≤ (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P08AtanShifted.lo = N3.frac (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eef2145976d7112
  have hBridge10 : q11EdgeS005G015082P08AtanShifted.hi = N3.frac (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d4c749b27c79f6b
  have hBridge11 : q11EdgeS005G015082P08AtanPositive.lo = N3.frac (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a2b45a13d4f8380
  have hBridge12 : q11EdgeS005G015082P08AtanPositive.hi = N3.frac (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aee7da69b1ac23fc
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G015082P08AtanShifted.lo = q11EdgeS005G015082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G015082P08AtanShifted.hi = q11EdgeS005G015082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G015082P08AtanValue_exact : atanI q11EdgeS005G015082P08AtanArgument = q11EdgeS005G015082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082P08AtanArgument q11EdgeS005G015082P08AtanMagnitude q11EdgeS005G015082P08AtanPositive q11EdgeS005G015082P08AtanValue
    q11EdgeS005G015082P08AtanMagnitude_exact q11EdgeS005G015082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P08AtanArgument = N3.frac (-227288436391218721) (417227179750000000) := by simp only [q11EdgeS005G015082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-227288436391218721 : Int) * 1 < (0 : Int) * 417227179750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082P08AtanPositive.lo = N3.frac (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a2b45a13d4f8380
  have hBridge10 : q11EdgeS005G015082P08AtanPositive.hi = N3.frac (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aee7da69b1ac23fc
  have hBridge11 : (-q11EdgeS005G015082P08AtanPositive.hi) = N3.frac (-1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-548448309183 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 232031031768329657743459990303568434907265174397516406181157607950826910363215176137944939108054309896747096743280502601100104061403254043332802930277153273968423736593874944 rfl
  have hInt14 : (-1470991943975678522367165721021444115198957753804034328230907763319584596402983863861750198742060182629573334657526261842477761038836262203915500182250642783772660435648532781 : Int) * 1099511627776 < ((-548448309183 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2716966566885304552951422607568415641324707644882680662664339585566980026817756130356393087068352745280486716987238365371103722360784896558410867574991685126031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G015082P08AtanPositive.hi)) = N3.frac (-548448309183) 1099511627776 := root129_rdn_cert (-548448309183 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G015082P08AtanPositive.lo) = N3.frac (-7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-548448309181 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1160155490126923672663149879272116831915716878292903600240704113620139010715407564749446385876341625106979858465659738447807433467685042469283273010696851675607823151332851711 rfl
  have hInt19 : (-7354959719864982123076943559537324599301424600416897143661148237965423161235274959786393559624538359433037822579350235897485388831365281473646768704799621392480980004915538463 : Int) * 1099511627776 ≤ (-548448309181 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13584832503141247380811263110087803549244147218108081743986781853968895675189448967722243745005693650779189210186934601413211698643255710539435079515647340324392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G015082P08AtanPositive.lo)) = N3.frac (-548448309181) 1099511627776 := root129_rup_cert (-548448309181 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G015082P08AtanValue.lo = N3.frac (-548448309183) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G015082P08AtanValue.hi = N3.frac (-548448309181) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-548448309183 : Int) * 1099511627776 = (-548448309183 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G015082P08AtanPositive.hi)) = q11EdgeS005G015082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-548448309181 : Int) * 1099511627776 = (-548448309181 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G015082P08AtanPositive.lo)) = q11EdgeS005G015082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G015082P08 : EV := ⟨⟨((-35715915039 : Rat) / 549755813888), ((-35715915025 : Rat) / 549755813888)⟩, ⟨((215484875867 : Rat) / 1099511627776), ((107742437955 : Rat) / 549755813888)⟩, ⟨((-548448309183 : Rat) / 1099511627776), ((-548448309181 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G015082P08AtU_exact : edge q11EdgeS005G015082P08U q11EdgeS005G015082Y = q11EdgeS005G015082P08 := by
  refine q11Edge082_exact q11EdgeS005G015082P08U q11EdgeS005G015082Y q11EdgeS005G015082P08LogArgument q11EdgeS005G015082P08AtanArgument q11EdgeS005G015082P08LogValue q11EdgeS005G015082P08AtanValue q11EdgeS005G015082P08
    q11EdgeS005G015082P08LogArgument_exact q11EdgeS005G015082P08AtanArgument_exact q11EdgeS005G015082P08LogValue_exact q11EdgeS005G015082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082P08U = N3.frac (-227288436391218721) (390560945858605000) := by simp only [q11EdgeS005G015082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (390560945858605000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-227288436391218721 : Int) * 1 < (0 : Int) * 390560945858605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G015082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082P08LogValue.lo = N3.frac (215484875867) (549755813888) := by simp only [q11EdgeS005G015082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082P08LogValue.hi = N3.frac (107742437955) (274877906944) := by simp only [q11EdgeS005G015082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (215484875867 : Int) * (1099511627776 : Int) = (215484875867 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.lo) = N3.frac (215484875867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (107742437955 : Int) * (549755813888 : Int) = (107742437955 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.hi) = N3.frac (107742437955) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082P08AtanValue.lo = N3.frac (-548448309183) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082P08AtanValue.hi = N3.frac (-548448309181) (1099511627776) := by simp only [q11EdgeS005G015082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((107742437955 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-442013375933 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.hi) - (1 : Rat)) = N3.frac (-442013375933) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-227288436391218721 : Int) * (-442013375933 : Int) * (214713150663364494743306240000 : Int) = (100464529079815518385400441693 : Int) * 390560945858605000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.hi) - (1 : Rat))) = N3.frac (100464529079815518385400441693) (214713150663364494743306240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (-548448309183 : Int) * (5367828766584112368582656 : Int) = (-2860344265988488958053125 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082P08AtanValue.lo) = N3.frac (-2860344265988488958053125) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((100464529079815518385400441693 : Int) * 5367828766584112368582656 + (-2860344265988488958053125 : Int) * 214713150663364494743306240000) * (214713150663364494743306240000 : Int) = (-13949241559724039936724558307 : Int) * 214713150663364494743306240000 * 5367828766584112368582656 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P08AtanValue.lo)) = N3.frac (-13949241559724039936724558307) (214713150663364494743306240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((215484875867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-884026751909 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.lo) - (1 : Rat)) = N3.frac (-884026751909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-227288436391218721 : Int) * (-884026751909 : Int) * (429426301326728989486612480000 : Int) = (200929058169404439535623288389 : Int) * 390560945858605000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.lo) - (1 : Rat))) = N3.frac (200929058169404439535623288389) (429426301326728989486612480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (-548448309181 : Int) * (5367828766584112368582656 : Int) = (-2860344265978058278559375 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082P08AtanValue.hi) = N3.frac (-2860344265978058278559375) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((200929058169404439535623288389 : Int) * 5367828766584112368582656 + (-2860344265978058278559375 : Int) * 429426301326728989486612480000) * (429426301326728989486612480000 : Int) = (-27898483108840222749126711611 : Int) * 429426301326728989486612480000 * 5367828766584112368582656 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P08AtanValue.hi)) = N3.frac (-27898483108840222749126711611) (429426301326728989486612480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (214713150663364494743306240000 : Nat) := by decide +kernel
  have hInt79 : (-71431830078 : Int) * 214713150663364494743306240000 ≤ (-13949241559724039936724558307 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-13949241559724039936724558307 : Int) * 1099511627776 < ((-71431830078 : Int)+1) * 214713150663364494743306240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P08AtanValue.lo))) = N3.frac (-71431830078) 1099511627776 := root129_rdn_cert (-71431830078 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (429426301326728989486612480000 : Nat) := by decide +kernel
  have hInt83 : ((-71431830050 : Int)-1) * 429426301326728989486612480000 < (-27898483108840222749126711611 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-27898483108840222749126711611 : Int) * 1099511627776 ≤ (-71431830050 : Int) * 429426301326728989486612480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P08AtanValue.hi))) = N3.frac (-71431830050) 1099511627776 := root129_rup_cert (-71431830050 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082P08.g.lo = N3.frac (-35715915039) (549755813888) := by simp only [q11EdgeS005G015082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-71431830078 : Int) * 549755813888 = (-35715915039 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P08AtanValue.lo))) = q11EdgeS005G015082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082P08.g.hi = N3.frac (-35715915025) (549755813888) := by simp only [q11EdgeS005G015082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-71431830050 : Int) * 549755813888 = (-35715915025 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082P08AtanValue.hi))) = q11EdgeS005G015082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082P08.l.lo = N3.frac (215484875867) (1099511627776) := by simp only [q11EdgeS005G015082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (215484875867 : Int) * 1099511627776 = (215484875867 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.lo) = q11EdgeS005G015082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082P08.l.hi = N3.frac (107742437955) (549755813888) := by simp only [q11EdgeS005G015082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (107742437955 : Int) * 549755813888 = (107742437955 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082P08LogValue.hi) = q11EdgeS005G015082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082P08.a.lo = N3.frac (-548448309183) (1099511627776) := by simp only [q11EdgeS005G015082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-548448309183 : Int) * 1099511627776 = (-548448309183 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082P08AtanValue.lo = q11EdgeS005G015082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082P08.a.hi = N3.frac (-548448309181) (1099511627776) := by simp only [q11EdgeS005G015082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-548448309181 : Int) * 1099511627776 = (-548448309181 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082P08AtanValue.hi = q11EdgeS005G015082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082P08_exact : edge (q11EdgeS005G015082X - pinnedEdge 8) q11EdgeS005G015082Y = q11EdgeS005G015082P08 := by
  rw [q11EdgeS005G015082P08U_exact]
  exact q11EdgeS005G015082P08AtU_exact

end Li2Lean.P0.Q11Data
end
