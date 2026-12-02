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

def q11EdgeS005G015082F02U : Rat := ((1237315110578550029 : Rat) / 390560945858605000)
def q11EdgeS005G015082F02LogArgument : Rat := ((1705027202388148295942496516055900841 : Rat) / 152537852429968186100652546025000000)
def q11EdgeS005G015082F02AtanArgument : Rat := ((1237315110578550029 : Rat) / 417227179750000000)
theorem q11EdgeS005G015082F02U_exact : q11EdgeS005G015082X + frequencyEdge 2 = q11EdgeS005G015082F02U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((260912745932037529 : Int) * 2 + (5 : Int) * 390560945858605000) * (390560945858605000 : Int) = (1237315110578550029 : Int) * 390560945858605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082X + frequencyEdge 2) = N3.frac (1237315110578550029) (390560945858605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082F02U = N3.frac (1237315110578550029) (390560945858605000) := by simp only [q11EdgeS005G015082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1237315110578550029 : Int) * 390560945858605000 = (1237315110578550029 : Int) * 390560945858605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G015082X + frequencyEdge 2) = q11EdgeS005G015082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G015082F02LogArgument_exact : q11EdgeS005G015082F02U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082F02LogArgument := by
  have hBridge1 : q11EdgeS005G015082F02U = N3.frac (1237315110578550029) (390560945858605000) := by simp only [q11EdgeS005G015082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1237315110578550029 : Int) * (1237315110578550029 : Int) * (152537852429968186100652546025000000 : Int) = (1530948682866009485879996516055900841 : Int) * 390560945858605000 * 390560945858605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F02U * q11EdgeS005G015082F02U) = N3.frac (1530948682866009485879996516055900841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02U ^ 2) = (q11EdgeS005G015082F02U * q11EdgeS005G015082F02U) := pow_two q11EdgeS005G015082F02U
  have hBridge8 : (q11EdgeS005G015082F02U ^ 2) = N3.frac (1530948682866009485879996516055900841) (152537852429968186100652546025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1530948682866009485879996516055900841 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 152537852429968186100652546025000000) * (152537852429968186100652546025000000 : Int) = (1705027202388148295942496516055900841 : Int) * 152537852429968186100652546025000000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082F02U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (1705027202388148295942496516055900841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082F02LogArgument = N3.frac (1705027202388148295942496516055900841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1705027202388148295942496516055900841 : Int) * 152537852429968186100652546025000000 = (1705027202388148295942496516055900841 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082F02U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082F02AtanArgument_exact : q11EdgeS005G015082F02U / q11EdgeS005G015082Y = q11EdgeS005G015082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G015082F02U = N3.frac (1237315110578550029) (390560945858605000) := by simp only [q11EdgeS005G015082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1237315110578550029 : Int) * 78112189171721 * (417227179750000000 : Int) = (1237315110578550029 : Int) * 390560945858605000 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F02U / q11EdgeS005G015082Y) = N3.frac (1237315110578550029) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082F02AtanArgument = N3.frac (1237315110578550029) (417227179750000000) := by simp only [q11EdgeS005G015082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1237315110578550029 : Int) * 417227179750000000 = (1237315110578550029 : Int) * 417227179750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082F02U / q11EdgeS005G015082Y) = q11EdgeS005G015082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082F02LogK : Int := 4
def q11EdgeS005G015082F02LogDown : Rat := ((384063939875 : Rat) / 549755813888)
def q11EdgeS005G015082F02LogUp : Rat := ((768127879751 : Rat) / 1099511627776)
def q11EdgeS005G015082F02LogY : Rat := ((-165691874013 : Rat) / 933819753763)
theorem q11EdgeS005G015082F02LogK_exact : logRed q11EdgeS005G015082F02LogArgument = q11EdgeS005G015082F02LogK := by
  have hBridge1 : q11EdgeS005G015082F02LogArgument = N3.frac (1705027202388148295942496516055900841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (152537852429968186100652546025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-20161249446795088498820963250939239 : Int) * 1705027202388148295942496516055900841 + (225357038881223232346017426860710460 : Int) * 152537852429968186100652546025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082F02LogArgument.num = (1705027202388148295942496516055900841 : Int) ∧ q11EdgeS005G015082F02LogArgument.den = (152537852429968186100652546025000000 : Nat) := N3.canonical hInt2 (-20161249446795088498820963250939239) (225357038881223232346017426860710460) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 1705027202388148295942496516055900841 := by decide +kernel
  have hInt6 : (1705027202388148295942496516055900841 : Nat) < 2 ^ (120 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1705027202388148295942496516055900841 = 120 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 152537852429968186100652546025000000 := by decide +kernel
  have hInt9 : (152537852429968186100652546025000000 : Nat) < 2 ^ (116 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 152537852429968186100652546025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2440605638879490977610440736400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1705027202388148295942496516055900841 : Int) * 1 * (2440605638879490977610440736400000000 : Int) = (1705027202388148295942496516055900841 : Int) * 152537852429968186100652546025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F02LogArgument / pow2z (4 : Int)) = N3.frac (1705027202388148295942496516055900841) (2440605638879490977610440736400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2440605638879490977610440736400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1705027202388148295942496516055900841 : Int) * 3 ≤ (4 : Int) * 2440605638879490977610440736400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2440605638879490977610440736400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2440605638879490977610440736400000000 ≤ (1705027202388148295942496516055900841 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G015082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (120 : Int) - 116 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1705027202388148295942496516055900841 : Int) - (Nat.log2 152537852429968186100652546025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G015082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G015082F02LogDown_exact : rdn (q11EdgeS005G015082F02LogArgument / pow2z q11EdgeS005G015082F02LogK) = q11EdgeS005G015082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G015082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G015082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F02LogArgument = N3.frac (1705027202388148295942496516055900841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2440605638879490977610440736400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1705027202388148295942496516055900841 : Int) * 1 * (2440605638879490977610440736400000000 : Int) = (1705027202388148295942496516055900841 : Int) * 152537852429968186100652546025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F02LogArgument / pow2z q11EdgeS005G015082F02LogK) = N3.frac (1705027202388148295942496516055900841) (2440605638879490977610440736400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2440605638879490977610440736400000000 : Nat) := by decide +kernel
  have hInt17 : (768127879750 : Int) * 2440605638879490977610440736400000000 ≤ (1705027202388148295942496516055900841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1705027202388148295942496516055900841 : Int) * 1099511627776 < ((768127879750 : Int)+1) * 2440605638879490977610440736400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082F02LogArgument / pow2z q11EdgeS005G015082F02LogK)) = N3.frac (768127879750) 1099511627776 := root129_rdn_cert (768127879750 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082F02LogDown = N3.frac (384063939875) (549755813888) := by simp only [q11EdgeS005G015082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (768127879750 : Int) * 549755813888 = (384063939875 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082F02LogArgument / pow2z q11EdgeS005G015082F02LogK)) = q11EdgeS005G015082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082F02LogUp_exact : rup (q11EdgeS005G015082F02LogArgument / pow2z q11EdgeS005G015082F02LogK) = q11EdgeS005G015082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G015082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G015082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F02LogArgument = N3.frac (1705027202388148295942496516055900841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2440605638879490977610440736400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1705027202388148295942496516055900841 : Int) * 1 * (2440605638879490977610440736400000000 : Int) = (1705027202388148295942496516055900841 : Int) * 152537852429968186100652546025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F02LogArgument / pow2z q11EdgeS005G015082F02LogK) = N3.frac (1705027202388148295942496516055900841) (2440605638879490977610440736400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2440605638879490977610440736400000000 : Nat) := by decide +kernel
  have hInt17 : ((768127879751 : Int)-1) * 2440605638879490977610440736400000000 < (1705027202388148295942496516055900841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1705027202388148295942496516055900841 : Int) * 1099511627776 ≤ (768127879751 : Int) * 2440605638879490977610440736400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082F02LogArgument / pow2z q11EdgeS005G015082F02LogK)) = N3.frac (768127879751) 1099511627776 := root129_rup_cert (768127879751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082F02LogUp = N3.frac (768127879751) (1099511627776) := by simp only [q11EdgeS005G015082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (768127879751 : Int) * 1099511627776 = (768127879751 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082F02LogArgument / pow2z q11EdgeS005G015082F02LogK)) = q11EdgeS005G015082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082F02LogY_exact : logCoordinate q11EdgeS005G015082F02LogDown = q11EdgeS005G015082F02LogY := by
  have hBridge1 : q11EdgeS005G015082F02LogDown = N3.frac (384063939875) (549755813888) := by simp only [q11EdgeS005G015082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((384063939875 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-165691874013 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082F02LogDown - (1 : Rat)) = N3.frac (-165691874013) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((384063939875 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (933819753763 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082F02LogDown + (1 : Rat)) = N3.frac (933819753763) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-165691874013 : Int) * 549755813888 * (933819753763 : Int) = (-165691874013 : Int) * 549755813888 * (933819753763 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082F02LogDown - (1 : Rat)) / (q11EdgeS005G015082F02LogDown + (1 : Rat))) = N3.frac (-165691874013) (933819753763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082F02LogDown = ((q11EdgeS005G015082F02LogDown - (1 : Rat)) / (q11EdgeS005G015082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082F02LogDown = N3.frac (-165691874013) (933819753763) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-165691874013 : Int) * 933819753763 = (-165691874013 : Int) * 933819753763 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082F02LogDown = q11EdgeS005G015082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082F02LogH0 : Rat := ((196206022745842637070515113540436045867835321881702549589010881008798736510925559647407559617875433439390963637518218628588 : Rat) / 194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865)
def q11EdgeS005G015082F02LogH1 : Rat := ((226922716259421050899214731283123134861199307909440215005851037145699576662782324775681835012104001 : Rat) / 667861544242521509905540868312091063540027766189318724000491598828267298707938100237336272331782755)
def q11EdgeS005G015082F02LogH2 : Rat := ((52235658502400831720736618534137446455575326209469857326353628704433499488 : Rat) / 255293095515075016144472256159260301598063886202640086554983960544068621465)
def q11EdgeS005G015082F02LogH3 : Rat := ((8574692924995633443459277582416471382711348288231 : Rat) / 58552164153954296153880704446994709369329131359197)
def q11EdgeS005G015082F02LogH4 : Rat := ((9839296831723348261779380 : Rat) / 86329913919281005313356731)
def q11EdgeS005G015082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082F02LogP1 : Rat := ((27453797113939864724169 : Rat) / 872019332517989952660169)
def q11EdgeS005G015082F02LogP2 : Rat := ((753710975973372845671886212747931270452740561 : Rat) / 760417716285120729271177979831100121679599108561)
def q11EdgeS005G015082F02LogP3 : Rat := ((20692228216922582153915786108689661250300159491549235140114383318809 : Rat) / 663098949389805236738888977037039744410555548578285939103854442971606809)
def q11EdgeS005G015082F02LogP4 : Rat := ((568080235302734219047218471689987028460736899357569346656012036419140409743458955574594721 : Rat) / 578235103240278363554580838365446808259764299731011882251507877773391600612933420118905863490721)
def q11EdgeS005G015082F02LogP5 : Rat := ((15595959524440483957543501001759169727844418915218847322483301676834190134091229928863421498867929765356628511849 : Rat) / 504232188766058547834798452086744102454713375280791928356043351356701191770457677813042364103689240166927088230197791849)
def q11EdgeS005G015082F02LogP6 : Rat := ((428168308581207103610519726242821993871409060967824731967878095701194440605613072387175951457495680099141666608690535040141761333178481 : Rat) / 439700216681863486744455058790953657869136654546275320604909853149991328001335969966124659851720423806146204976153597087660032928210947295162481)
theorem q11EdgeS005G015082F02LogH6_exact : hsum (q11EdgeS005G015082F02LogY ^ 2) 6 0 = q11EdgeS005G015082F02LogH6 := by
  have hBridge1 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge8 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082F02LogH5_exact : hsum (q11EdgeS005G015082F02LogY ^ 2) 5 1 = q11EdgeS005G015082F02LogH5 := by
  have hBridge1 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge8 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27453797113939864724169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 872019332517989952660169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH6)) = q11EdgeS005G015082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F02LogY ^ 2) 5 0 q11EdgeS005G015082F02LogH6 q11EdgeS005G015082F02LogH5 q11EdgeS005G015082F02LogH6_exact hBridge32
theorem q11EdgeS005G015082F02LogH4_exact : hsum (q11EdgeS005G015082F02LogY ^ 2) 4 2 = q11EdgeS005G015082F02LogH4 := by
  have hBridge1 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge8 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F02LogH4 = N3.frac (9839296831723348261779380) (86329913919281005313356731) := by simp only [q11EdgeS005G015082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9592212657697889479261859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27453797113939864724169 : Int) * (1 : Int) * (9592212657697889479261859 : Int) = (27453797113939864724169 : Int) * 872019332517989952660169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH5) = N3.frac (27453797113939864724169) (9592212657697889479261859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9592212657697889479261859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (86329913919281005313356731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9592212657697889479261859 + (27453797113939864724169 : Int) * 9) * (86329913919281005313356731 : Int) = (9839296831723348261779380 : Int) * 9 * 9592212657697889479261859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH5)) = N3.frac (9839296831723348261779380) (86329913919281005313356731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86329913919281005313356731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (86329913919281005313356731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9839296831723348261779380 : Int) * 86329913919281005313356731 = (9839296831723348261779380 : Int) * 86329913919281005313356731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH5)) = q11EdgeS005G015082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F02LogY ^ 2) 4 1 q11EdgeS005G015082F02LogH5 q11EdgeS005G015082F02LogH4 q11EdgeS005G015082F02LogH5_exact hBridge32
theorem q11EdgeS005G015082F02LogH3_exact : hsum (q11EdgeS005G015082F02LogY ^ 2) 3 3 = q11EdgeS005G015082F02LogH3 := by
  have hBridge1 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge8 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F02LogH3 = N3.frac (8574692924995633443459277582416471382711348288231) (58552164153954296153880704446994709369329131359197) := by simp only [q11EdgeS005G015082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F02LogH4 = N3.frac (9839296831723348261779380) (86329913919281005313356731) := by simp only [q11EdgeS005G015082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (86329913919281005313356731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8364594879136328021982957778142101338475590194171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27453797113939864724169 : Int) * (9839296831723348261779380 : Int) * (8364594879136328021982957778142101338475590194171 : Int) = (30014006551329345925188543467767149176536870580 : Int) * 872019332517989952660169 * 86329913919281005313356731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH4) = N3.frac (30014006551329345925188543467767149176536870580) (8364594879136328021982957778142101338475590194171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8364594879136328021982957778142101338475590194171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (58552164153954296153880704446994709369329131359197 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8364594879136328021982957778142101338475590194171 + (30014006551329345925188543467767149176536870580 : Int) * 7) * (58552164153954296153880704446994709369329131359197 : Int) = (8574692924995633443459277582416471382711348288231 : Int) * 7 * 8364594879136328021982957778142101338475590194171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH4)) = N3.frac (8574692924995633443459277582416471382711348288231) (58552164153954296153880704446994709369329131359197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58552164153954296153880704446994709369329131359197 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (58552164153954296153880704446994709369329131359197 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8574692924995633443459277582416471382711348288231 : Int) * 58552164153954296153880704446994709369329131359197 = (8574692924995633443459277582416471382711348288231 : Int) * 58552164153954296153880704446994709369329131359197 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH4)) = q11EdgeS005G015082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F02LogY ^ 2) 3 2 q11EdgeS005G015082F02LogH4 q11EdgeS005G015082F02LogH3 q11EdgeS005G015082F02LogH4_exact hBridge32
theorem q11EdgeS005G015082F02LogH2_exact : hsum (q11EdgeS005G015082F02LogY ^ 2) 2 4 = q11EdgeS005G015082F02LogH2 := by
  have hBridge1 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge8 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F02LogH2 = N3.frac (52235658502400831720736618534137446455575326209469857326353628704433499488) (255293095515075016144472256159260301598063886202640086554983960544068621465) := by simp only [q11EdgeS005G015082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F02LogH3 = N3.frac (8574692924995633443459277582416471382711348288231) (58552164153954296153880704446994709369329131359197) := by simp only [q11EdgeS005G015082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (58552164153954296153880704446994709369329131359197 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51058619103015003228894451231852060319612777240528017310996792108813724293 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27453797113939864724169 : Int) * (8574692924995633443459277582416471382711348288231 : Int) * (51058619103015003228894451231852060319612777240528017310996792108813724293 : Int) = (235407879877165698368433460457077227192509793788368003071367319123955039 : Int) * 872019332517989952660169 * 58552164153954296153880704446994709369329131359197 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH3) = N3.frac (235407879877165698368433460457077227192509793788368003071367319123955039) (51058619103015003228894451231852060319612777240528017310996792108813724293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51058619103015003228894451231852060319612777240528017310996792108813724293 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (255293095515075016144472256159260301598063886202640086554983960544068621465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51058619103015003228894451231852060319612777240528017310996792108813724293 + (235407879877165698368433460457077227192509793788368003071367319123955039 : Int) * 5) * (255293095515075016144472256159260301598063886202640086554983960544068621465 : Int) = (52235658502400831720736618534137446455575326209469857326353628704433499488 : Int) * 5 * 51058619103015003228894451231852060319612777240528017310996792108813724293 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH3)) = N3.frac (52235658502400831720736618534137446455575326209469857326353628704433499488) (255293095515075016144472256159260301598063886202640086554983960544068621465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (255293095515075016144472256159260301598063886202640086554983960544068621465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (255293095515075016144472256159260301598063886202640086554983960544068621465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52235658502400831720736618534137446455575326209469857326353628704433499488 : Int) * 255293095515075016144472256159260301598063886202640086554983960544068621465 = (52235658502400831720736618534137446455575326209469857326353628704433499488 : Int) * 255293095515075016144472256159260301598063886202640086554983960544068621465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH3)) = q11EdgeS005G015082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F02LogY ^ 2) 2 3 q11EdgeS005G015082F02LogH3 q11EdgeS005G015082F02LogH2 q11EdgeS005G015082F02LogH3_exact hBridge32
theorem q11EdgeS005G015082F02LogH1_exact : hsum (q11EdgeS005G015082F02LogY ^ 2) 1 5 = q11EdgeS005G015082F02LogH1 := by
  have hBridge1 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge8 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F02LogH1 = N3.frac (226922716259421050899214731283123134861199307909440215005851037145699576662782324775681835012104001) (667861544242521509905540868312091063540027766189318724000491598828267298707938100237336272331782755) := by simp only [q11EdgeS005G015082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F02LogH2 = N3.frac (52235658502400831720736618534137446455575326209469857326353628704433499488) (255293095515075016144472256159260301598063886202640086554983960544068621465) := by simp only [q11EdgeS005G015082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (255293095515075016144472256159260301598063886202640086554983960544068621465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (222620514747507169968513622770697021180009255396439574666830532942755766235979366745778757443927585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27453797113939864724169 : Int) * (52235658502400831720736618534137446455575326209469857326353628704433499488 : Int) * (222620514747507169968513622770697021180009255396439574666830532942755766235979366745778757443927585 : Int) = (1434067170637960310233702837475371227063350837666880113006834734314603475600986009967692522725472 : Int) * 872019332517989952660169 * 255293095515075016144472256159260301598063886202640086554983960544068621465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH2) = N3.frac (1434067170637960310233702837475371227063350837666880113006834734314603475600986009967692522725472) (222620514747507169968513622770697021180009255396439574666830532942755766235979366745778757443927585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (222620514747507169968513622770697021180009255396439574666830532942755766235979366745778757443927585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (667861544242521509905540868312091063540027766189318724000491598828267298707938100237336272331782755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 222620514747507169968513622770697021180009255396439574666830532942755766235979366745778757443927585 + (1434067170637960310233702837475371227063350837666880113006834734314603475600986009967692522725472 : Int) * 3) * (667861544242521509905540868312091063540027766189318724000491598828267298707938100237336272331782755 : Int) = (226922716259421050899214731283123134861199307909440215005851037145699576662782324775681835012104001 : Int) * 3 * 222620514747507169968513622770697021180009255396439574666830532942755766235979366745778757443927585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH2)) = N3.frac (226922716259421050899214731283123134861199307909440215005851037145699576662782324775681835012104001) (667861544242521509905540868312091063540027766189318724000491598828267298707938100237336272331782755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (667861544242521509905540868312091063540027766189318724000491598828267298707938100237336272331782755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (667861544242521509905540868312091063540027766189318724000491598828267298707938100237336272331782755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (226922716259421050899214731283123134861199307909440215005851037145699576662782324775681835012104001 : Int) * 667861544242521509905540868312091063540027766189318724000491598828267298707938100237336272331782755 = (226922716259421050899214731283123134861199307909440215005851037145699576662782324775681835012104001 : Int) * 667861544242521509905540868312091063540027766189318724000491598828267298707938100237336272331782755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH2)) = q11EdgeS005G015082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F02LogY ^ 2) 1 4 q11EdgeS005G015082F02LogH2 q11EdgeS005G015082F02LogH1 q11EdgeS005G015082F02LogH2_exact hBridge32
theorem q11EdgeS005G015082F02LogH0_exact : hsum (q11EdgeS005G015082F02LogY ^ 2) 0 6 = q11EdgeS005G015082F02LogH0 := by
  have hBridge1 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge8 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082F02LogH0 = N3.frac (196206022745842637070515113540436045867835321881702549589010881008798736510925559647407559617875433439390963637518218628588) (194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865) := by simp only [q11EdgeS005G015082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082F02LogH1 = N3.frac (226922716259421050899214731283123134861199307909440215005851037145699576662782324775681835012104001) (667861544242521509905540868312091063540027766189318724000491598828267298707938100237336272331782755) := by simp only [q11EdgeS005G015082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (667861544242521509905540868312091063540027766189318724000491598828267298707938100237336272331782755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27453797113939864724169 : Int) * (226922716259421050899214731283123134861199307909440215005851037145699576662782324775681835012104001 : Int) * (194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 : Int) = (2076630070910096154117709487039566422770672398597657171934190736468777679299353689386249437955075975124034668892068766723 : Int) * 872019332517989952660169 * 667861544242521509905540868312091063540027766189318724000491598828267298707938100237336272331782755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH1) = N3.frac (2076630070910096154117709487039566422770672398597657171934190736468777679299353689386249437955075975124034668892068766723) (194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 + (2076630070910096154117709487039566422770672398597657171934190736468777679299353689386249437955075975124034668892068766723 : Int) * 1) * (194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 : Int) = (196206022745842637070515113540436045867835321881702549589010881008798736510925559647407559617875433439390963637518218628588 : Int) * 1 * 194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH1)) = N3.frac (196206022745842637070515113540436045867835321881702549589010881008798736510925559647407559617875433439390963637518218628588) (194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (196206022745842637070515113540436045867835321881702549589010881008798736510925559647407559617875433439390963637518218628588 : Int) * 194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 = (196206022745842637070515113540436045867835321881702549589010881008798736510925559647407559617875433439390963637518218628588 : Int) * 194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082F02LogY ^ 2) * q11EdgeS005G015082F02LogH1)) = q11EdgeS005G015082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082F02LogY ^ 2) 0 5 q11EdgeS005G015082F02LogH1 q11EdgeS005G015082F02LogH0 q11EdgeS005G015082F02LogH1_exact hBridge32
theorem q11EdgeS005G015082F02LogP0_exact : (q11EdgeS005G015082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082F02LogP0 := by
  have hBridge1 : q11EdgeS005G015082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082F02LogP1_exact : (q11EdgeS005G015082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082F02LogP1 := by
  have hBridge1 : q11EdgeS005G015082F02LogP1 = N3.frac (27453797113939864724169) (872019332517989952660169) := by simp only [q11EdgeS005G015082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge10 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (27453797113939864724169 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 1 * 872019332517989952660169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F02LogP0 * (q11EdgeS005G015082F02LogY ^ 2)) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27453797113939864724169 : Int) * 872019332517989952660169 = (27453797113939864724169 : Int) * 872019332517989952660169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F02LogP0 * (q11EdgeS005G015082F02LogY ^ 2)) = q11EdgeS005G015082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F02LogY ^ 2) 0 q11EdgeS005G015082F02LogP0 q11EdgeS005G015082F02LogP1 q11EdgeS005G015082F02LogP0_exact hBridge19
theorem q11EdgeS005G015082F02LogP2_exact : (q11EdgeS005G015082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082F02LogP2 := by
  have hBridge1 : q11EdgeS005G015082F02LogP2 = N3.frac (753710975973372845671886212747931270452740561) (760417716285120729271177979831100121679599108561) := by simp only [q11EdgeS005G015082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F02LogP1 = N3.frac (27453797113939864724169) (872019332517989952660169) := by simp only [q11EdgeS005G015082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge10 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge9.trans hBridge8
  have hInt11 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (760417716285120729271177979831100121679599108561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27453797113939864724169 : Int) * (27453797113939864724169 : Int) * (760417716285120729271177979831100121679599108561 : Int) = (753710975973372845671886212747931270452740561 : Int) * 872019332517989952660169 * 872019332517989952660169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F02LogP1 * (q11EdgeS005G015082F02LogY ^ 2)) = N3.frac (753710975973372845671886212747931270452740561) (760417716285120729271177979831100121679599108561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (760417716285120729271177979831100121679599108561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (760417716285120729271177979831100121679599108561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (753710975973372845671886212747931270452740561 : Int) * 760417716285120729271177979831100121679599108561 = (753710975973372845671886212747931270452740561 : Int) * 760417716285120729271177979831100121679599108561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F02LogP1 * (q11EdgeS005G015082F02LogY ^ 2)) = q11EdgeS005G015082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F02LogY ^ 2) 1 q11EdgeS005G015082F02LogP1 q11EdgeS005G015082F02LogP2 q11EdgeS005G015082F02LogP1_exact hBridge19
theorem q11EdgeS005G015082F02LogP3_exact : (q11EdgeS005G015082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082F02LogP3 := by
  have hBridge1 : q11EdgeS005G015082F02LogP3 = N3.frac (20692228216922582153915786108689661250300159491549235140114383318809) (663098949389805236738888977037039744410555548578285939103854442971606809) := by simp only [q11EdgeS005G015082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F02LogP2 = N3.frac (753710975973372845671886212747931270452740561) (760417716285120729271177979831100121679599108561) := by simp only [q11EdgeS005G015082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge10 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge9.trans hBridge8
  have hInt11 : (760417716285120729271177979831100121679599108561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (663098949389805236738888977037039744410555548578285939103854442971606809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (753710975973372845671886212747931270452740561 : Int) * (27453797113939864724169 : Int) * (663098949389805236738888977037039744410555548578285939103854442971606809 : Int) = (20692228216922582153915786108689661250300159491549235140114383318809 : Int) * 760417716285120729271177979831100121679599108561 * 872019332517989952660169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F02LogP2 * (q11EdgeS005G015082F02LogY ^ 2)) = N3.frac (20692228216922582153915786108689661250300159491549235140114383318809) (663098949389805236738888977037039744410555548578285939103854442971606809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (663098949389805236738888977037039744410555548578285939103854442971606809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (663098949389805236738888977037039744410555548578285939103854442971606809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20692228216922582153915786108689661250300159491549235140114383318809 : Int) * 663098949389805236738888977037039744410555548578285939103854442971606809 = (20692228216922582153915786108689661250300159491549235140114383318809 : Int) * 663098949389805236738888977037039744410555548578285939103854442971606809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F02LogP2 * (q11EdgeS005G015082F02LogY ^ 2)) = q11EdgeS005G015082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F02LogY ^ 2) 2 q11EdgeS005G015082F02LogP2 q11EdgeS005G015082F02LogP3 q11EdgeS005G015082F02LogP2_exact hBridge19
theorem q11EdgeS005G015082F02LogP4_exact : (q11EdgeS005G015082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082F02LogP4 := by
  have hBridge1 : q11EdgeS005G015082F02LogP4 = N3.frac (568080235302734219047218471689987028460736899357569346656012036419140409743458955574594721) (578235103240278363554580838365446808259764299731011882251507877773391600612933420118905863490721) := by simp only [q11EdgeS005G015082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F02LogP3 = N3.frac (20692228216922582153915786108689661250300159491549235140114383318809) (663098949389805236738888977037039744410555548578285939103854442971606809) := by simp only [q11EdgeS005G015082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge10 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge9.trans hBridge8
  have hInt11 : (663098949389805236738888977037039744410555548578285939103854442971606809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (578235103240278363554580838365446808259764299731011882251507877773391600612933420118905863490721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20692228216922582153915786108689661250300159491549235140114383318809 : Int) * (27453797113939864724169 : Int) * (578235103240278363554580838365446808259764299731011882251507877773391600612933420118905863490721 : Int) = (568080235302734219047218471689987028460736899357569346656012036419140409743458955574594721 : Int) * 663098949389805236738888977037039744410555548578285939103854442971606809 * 872019332517989952660169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F02LogP3 * (q11EdgeS005G015082F02LogY ^ 2)) = N3.frac (568080235302734219047218471689987028460736899357569346656012036419140409743458955574594721) (578235103240278363554580838365446808259764299731011882251507877773391600612933420118905863490721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (578235103240278363554580838365446808259764299731011882251507877773391600612933420118905863490721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (578235103240278363554580838365446808259764299731011882251507877773391600612933420118905863490721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (568080235302734219047218471689987028460736899357569346656012036419140409743458955574594721 : Int) * 578235103240278363554580838365446808259764299731011882251507877773391600612933420118905863490721 = (568080235302734219047218471689987028460736899357569346656012036419140409743458955574594721 : Int) * 578235103240278363554580838365446808259764299731011882251507877773391600612933420118905863490721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F02LogP3 * (q11EdgeS005G015082F02LogY ^ 2)) = q11EdgeS005G015082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F02LogY ^ 2) 3 q11EdgeS005G015082F02LogP3 q11EdgeS005G015082F02LogP4 q11EdgeS005G015082F02LogP3_exact hBridge19
theorem q11EdgeS005G015082F02LogP5_exact : (q11EdgeS005G015082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082F02LogP5 := by
  have hBridge1 : q11EdgeS005G015082F02LogP5 = N3.frac (15595959524440483957543501001759169727844418915218847322483301676834190134091229928863421498867929765356628511849) (504232188766058547834798452086744102454713375280791928356043351356701191770457677813042364103689240166927088230197791849) := by simp only [q11EdgeS005G015082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F02LogP4 = N3.frac (568080235302734219047218471689987028460736899357569346656012036419140409743458955574594721) (578235103240278363554580838365446808259764299731011882251507877773391600612933420118905863490721) := by simp only [q11EdgeS005G015082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge10 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge9.trans hBridge8
  have hInt11 : (578235103240278363554580838365446808259764299731011882251507877773391600612933420118905863490721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (504232188766058547834798452086744102454713375280791928356043351356701191770457677813042364103689240166927088230197791849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (568080235302734219047218471689987028460736899357569346656012036419140409743458955574594721 : Int) * (27453797113939864724169 : Int) * (504232188766058547834798452086744102454713375280791928356043351356701191770457677813042364103689240166927088230197791849 : Int) = (15595959524440483957543501001759169727844418915218847322483301676834190134091229928863421498867929765356628511849 : Int) * 578235103240278363554580838365446808259764299731011882251507877773391600612933420118905863490721 * 872019332517989952660169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F02LogP4 * (q11EdgeS005G015082F02LogY ^ 2)) = N3.frac (15595959524440483957543501001759169727844418915218847322483301676834190134091229928863421498867929765356628511849) (504232188766058547834798452086744102454713375280791928356043351356701191770457677813042364103689240166927088230197791849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (504232188766058547834798452086744102454713375280791928356043351356701191770457677813042364103689240166927088230197791849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (504232188766058547834798452086744102454713375280791928356043351356701191770457677813042364103689240166927088230197791849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15595959524440483957543501001759169727844418915218847322483301676834190134091229928863421498867929765356628511849 : Int) * 504232188766058547834798452086744102454713375280791928356043351356701191770457677813042364103689240166927088230197791849 = (15595959524440483957543501001759169727844418915218847322483301676834190134091229928863421498867929765356628511849 : Int) * 504232188766058547834798452086744102454713375280791928356043351356701191770457677813042364103689240166927088230197791849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F02LogP4 * (q11EdgeS005G015082F02LogY ^ 2)) = q11EdgeS005G015082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F02LogY ^ 2) 4 q11EdgeS005G015082F02LogP4 q11EdgeS005G015082F02LogP5 q11EdgeS005G015082F02LogP4_exact hBridge19
theorem q11EdgeS005G015082F02LogP6_exact : (q11EdgeS005G015082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082F02LogP6 := by
  have hBridge1 : q11EdgeS005G015082F02LogP6 = N3.frac (428168308581207103610519726242821993871409060967824731967878095701194440605613072387175951457495680099141666608690535040141761333178481) (439700216681863486744455058790953657869136654546275320604909853149991328001335969966124659851720423806146204976153597087660032928210947295162481) := by simp only [q11EdgeS005G015082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082F02LogP5 = N3.frac (15595959524440483957543501001759169727844418915218847322483301676834190134091229928863421498867929765356628511849) (504232188766058547834798452086744102454713375280791928356043351356701191770457677813042364103689240166927088230197791849) := by simp only [q11EdgeS005G015082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge10 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge9.trans hBridge8
  have hInt11 : (504232188766058547834798452086744102454713375280791928356043351356701191770457677813042364103689240166927088230197791849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (439700216681863486744455058790953657869136654546275320604909853149991328001335969966124659851720423806146204976153597087660032928210947295162481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15595959524440483957543501001759169727844418915218847322483301676834190134091229928863421498867929765356628511849 : Int) * (27453797113939864724169 : Int) * (439700216681863486744455058790953657869136654546275320604909853149991328001335969966124659851720423806146204976153597087660032928210947295162481 : Int) = (428168308581207103610519726242821993871409060967824731967878095701194440605613072387175951457495680099141666608690535040141761333178481 : Int) * 504232188766058547834798452086744102454713375280791928356043351356701191770457677813042364103689240166927088230197791849 * 872019332517989952660169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082F02LogP5 * (q11EdgeS005G015082F02LogY ^ 2)) = N3.frac (428168308581207103610519726242821993871409060967824731967878095701194440605613072387175951457495680099141666608690535040141761333178481) (439700216681863486744455058790953657869136654546275320604909853149991328001335969966124659851720423806146204976153597087660032928210947295162481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (439700216681863486744455058790953657869136654546275320604909853149991328001335969966124659851720423806146204976153597087660032928210947295162481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (439700216681863486744455058790953657869136654546275320604909853149991328001335969966124659851720423806146204976153597087660032928210947295162481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (428168308581207103610519726242821993871409060967824731967878095701194440605613072387175951457495680099141666608690535040141761333178481 : Int) * 439700216681863486744455058790953657869136654546275320604909853149991328001335969966124659851720423806146204976153597087660032928210947295162481 = (428168308581207103610519726242821993871409060967824731967878095701194440605613072387175951457495680099141666608690535040141761333178481 : Int) * 439700216681863486744455058790953657869136654546275320604909853149991328001335969966124659851720423806146204976153597087660032928210947295162481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082F02LogP5 * (q11EdgeS005G015082F02LogY ^ 2)) = q11EdgeS005G015082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F02LogY ^ 2) 5 q11EdgeS005G015082F02LogP5 q11EdgeS005G015082F02LogP6 q11EdgeS005G015082F02LogP5_exact hBridge19
def q11EdgeS005G015082F02LogPositive : QI := ⟨((2654137029199 : Rat) / 1099511627776), ((1327068514993 : Rat) / 549755813888)⟩
theorem q11EdgeS005G015082F02LogPositive_exact : logPos q11EdgeS005G015082F02LogArgument q11EdgeS005G015082F02LogK = q11EdgeS005G015082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082F02LogArgument q11EdgeS005G015082F02LogK q11EdgeS005G015082F02LogDown q11EdgeS005G015082F02LogUp q11EdgeS005G015082F02LogY q11EdgeS005G015082F02LogH0 q11EdgeS005G015082F02LogP6 q11EdgeS005G015082F02LogPositive
    q11EdgeS005G015082F02LogDown_exact q11EdgeS005G015082F02LogUp_exact q11EdgeS005G015082F02LogY_exact q11EdgeS005G015082F02LogH0_exact q11EdgeS005G015082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F02LogDown = N3.frac (384063939875) (549755813888) := by simp only [q11EdgeS005G015082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082F02LogUp = N3.frac (768127879751) (1099511627776) := by simp only [q11EdgeS005G015082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082F02LogY = N3.frac (-165691874013) (933819753763) := by simp only [q11EdgeS005G015082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082F02LogH0 = N3.frac (196206022745842637070515113540436045867835321881702549589010881008798736510925559647407559617875433439390963637518218628588) (194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865) := by simp only [q11EdgeS005G015082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082F02LogP6 = N3.frac (428168308581207103610519726242821993871409060967824731967878095701194440605613072387175951457495680099141666608690535040141761333178481) (439700216681863486744455058790953657869136654546275320604909853149991328001335969966124659851720423806146204976153597087660032928210947295162481) := by simp only [q11EdgeS005G015082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (384063939875 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (933819753763 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-165691874013 : Int) * 1 < (0 : Int) * 933819753763 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G015082F02LogY) = N3.frac (165691874013) (933819753763) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-165691874013) (933819753763))
  have hInt18 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-165691874013 : Int) * (196206022745842637070515113540436045867835321881702549589010881008798736510925559647407559617875433439390963637518218628588 : Int) * (181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995 : Int) = (-32509743601395970541011473589754319693017259402254360936443275825396014594441861027119770070268802740167334818478332881000192536083644 : Int) * 933819753763 * 194129392674932540916397404053396479445064649483104892417076690272329958831626205958021310179920357464266928968626149861865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogH0) = N3.frac (-32509743601395970541011473589754319693017259402254360936443275825396014594441861027119770070268802740167334818478332881000192536083644) (181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-32509743601395970541011473589754319693017259402254360936443275825396014594441861027119770070268802740167334818478332881000192536083644 : Int) * (181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995 : Int) = (-65019487202791941082022947179508639386034518804508721872886551650792029188883722054239540140537605480334669636956665762000385072167288 : Int) * 1 * 181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogH0)) = N3.frac (-65019487202791941082022947179508639386034518804508721872886551650792029188883722054239540140537605480334669636956665762000385072167288) (181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (439700216681863486744455058790953657869136654546275320604909853149991328001335969966124659851720423806146204976153597087660032928210947295162481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (410600748071395506099687637505788033283301338025800414376080799277337391819792922408801293314095698250573452376808677319265405874878418659289598888496166003 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (165691874013 : Int) * (428168308581207103610519726242821993871409060967824731967878095701194440605613072387175951457495680099141666608690535040141761333178481 : Int) * (410600748071395506099687637505788033283301338025800414376080799277337391819792922408801293314095698250573452376808677319265405874878418659289598888496166003 : Int) = (70944009441796674190894871902076911654126968252667451335887150995864666146441252610601806905758777951478732373166001102776730616476923790694714253 : Int) * 933819753763 * 439700216681863486744455058790953657869136654546275320604909853149991328001335969966124659851720423806146204976153597087660032928210947295162481 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G015082F02LogY) * q11EdgeS005G015082F02LogP6) = N3.frac (70944009441796674190894871902076911654126968252667451335887150995864666146441252610601806905758777951478732373166001102776730616476923790694714253) (410600748071395506099687637505788033283301338025800414376080799277337391819792922408801293314095698250573452376808677319265405874878418659289598888496166003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (933819753763 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-165691874013 : Int) * (-165691874013 : Int) * (872019332517989952660169 : Int) = (27453797113939864724169 : Int) * 933819753763 * 933819753763 := by decide +kernel
  have hBridge37 : (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) = N3.frac (27453797113939864724169) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G015082F02LogY ^ 2) = (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogY) := pow_two q11EdgeS005G015082F02LogY
  have hBridge39 : (q11EdgeS005G015082F02LogY ^ 2) = N3.frac (27453797113939864724169) (872019332517989952660169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 872019332517989952660169 - (27453797113939864724169 : Int) * 1) * (872019332517989952660169 : Int) = (844565535404050087936000 : Int) * 1 * 872019332517989952660169 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G015082F02LogY ^ 2)) = N3.frac (844565535404050087936000) (872019332517989952660169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (410600748071395506099687637505788033283301338025800414376080799277337391819792922408801293314095698250573452376808677319265405874878418659289598888496166003 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (872019332517989952660169 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (397673798849026663471396868960863644384914048046080797987409849060753981741977939073036566513845101653602008665120895437852593888493506694317534852677632000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (844565535404050087936000 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (70944009441796674190894871902076911654126968252667451335887150995864666146441252610601806905758777951478732373166001102776730616476923790694714253 : Int) * 872019332517989952660169 * (397673798849026663471396868960863644384914048046080797987409849060753981741977939073036566513845101653602008665120895437852593888493506694317534852677632000 : Int) = (70944009441796674190894871902076911654126968252667451335887150995864666146441252610601806905758777951478732373166001102776730616476923790694714253 : Int) * 410600748071395506099687637505788033283301338025800414376080799277337391819792922408801293314095698250573452376808677319265405874878418659289598888496166003 * (844565535404050087936000 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G015082F02LogY) * q11EdgeS005G015082F02LogP6) / ((1 : Rat) - (q11EdgeS005G015082F02LogY ^ 2))) = N3.frac (70944009441796674190894871902076911654126968252667451335887150995864666146441252610601806905758777951478732373166001102776730616476923790694714253) (397673798849026663471396868960863644384914048046080797987409849060753981741977939073036566513845101653602008665120895437852593888493506694317534852677632000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (397673798849026663471396868960863644384914048046080797987409849060753981741977939073036566513845101653602008665120895437852593888493506694317534852677632000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (70944009441796674190894871902076911654126968252667451335887150995864666146441252610601806905758777951478732373166001102776730616476923790694714253 : Int) * (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 : Int) = (70944009441796674190894871902076911654126968252667451335887150995864666146441252610601806905758777951478732373166001102776730616476923790694714253 : Int) * 1 * 397673798849026663471396868960863644384914048046080797987409849060753981741977939073036566513845101653602008665120895437852593888493506694317534852677632000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G015082F02LogY) * q11EdgeS005G015082F02LogP6) / ((1 : Rat) - (q11EdgeS005G015082F02LogY ^ 2)))) = N3.frac (70944009441796674190894871902076911654126968252667451335887150995864666146441252610601806905758777951478732373166001102776730616476923790694714253) (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G015082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G015082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G015082F02LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G015082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((768127879751 : Int) * 549755813888 - (384063939875 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G015082F02LogUp - q11EdgeS005G015082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (768127879750 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (384063939875 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (768127879750 : Int) = (1 : Int) * 1099511627776 * (384063939875 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082F02LogUp - q11EdgeS005G015082F02LogDown) / q11EdgeS005G015082F02LogDown) = N3.frac (1) (768127879750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-65019487202791941082022947179508639386034518804508721872886551650792029188883722054239540140537605480334669636956665762000385072167288 : Int) * 198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 - (70944009441796674190894871902076911654126968252667451335887150995864666146441252610601806905758777951478732373166001102776730616476923790694714253 : Int) * 181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995) * (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 : Int) = (-71315867630843696111236803704975336651218033503213240296867226862218425170279629948189905710136335107720081241905564810337284070619062090365410053685152653 : Int) * 181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995 * 198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082F02LogY) * q11EdgeS005G015082F02LogP6) / ((1 : Rat) - (q11EdgeS005G015082F02LogY ^ 2))))) = N3.frac (-71315867630843696111236803704975336651218033503213240296867226862218425170279629948189905710136335107720081241905564810337284070619062090365410053685152653) (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G015082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (758502576540044142668527353212096489686802002041017147040195177194126094325977209230492718723001673991397874193422118068413913514124883068690366464000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-71315867630843696111236803704975336651218033503213240296867226862218425170279629948189905710136335107720081241905564810337284070619062090365410053685152653 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000) * (758502576540044142668527353212096489686802002041017147040195177194126094325977209230492718723001673991397874193422118068413913514124883068690366464000000000000000000000 : Int) = (1830967244257688963454753128626548372374059957981687517614760709021152781187445344958639244176677169895155525111750226754894894453776946618829010641385136658546586312827 : Int) * 198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082F02LogY) * q11EdgeS005G015082F02LogP6) / ((1 : Rat) - (q11EdgeS005G015082F02LogY ^ 2))))) + ((q11EdgeS005G015082F02LogK : Rat) * L2.lo)) = N3.frac (1830967244257688963454753128626548372374059957981687517614760709021152781187445344958639244176677169895155525111750226754894894453776946618829010641385136658546586312827) (758502576540044142668527353212096489686802002041017147040195177194126094325977209230492718723001673991397874193422118068413913514124883068690366464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (28405271346359047390814062068633117456065289146148628427672132075768141552998424219502611893846078689543000618937206816989470992035250478165538203762688000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-65019487202791941082022947179508639386034518804508721872886551650792029188883722054239540140537605480334669636956665762000385072167288 : Int) * 198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 + (70944009441796674190894871902076911654126968252667451335887150995864666146441252610601806905758777951478732373166001102776730616476923790694714253 : Int) * 181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995) * (28405271346359047390814062068633117456065289146148628427672132075768141552998424219502611893846078689543000618937206816989470992035250478165538203762688000 : Int) = (-10187981069850811032520493617597941835294887170708471970218903455777731882650042522186771498418960185171789334135442866286468837866514408201651781756532021 : Int) * 181281861665866241261186146222195118539201361865928915865615160806394179568437110824577383386919873434232682680786682816409510763947995 * 198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F02LogY) * q11EdgeS005G015082F02LogP6) / ((1 : Rat) - (q11EdgeS005G015082F02LogY ^ 2))))) = N3.frac (-10187981069850811032520493617597941835294887170708471970218903455777731882650042522186771498418960185171789334135442866286468837866514408201651781756532021) (28405271346359047390814062068633117456065289146148628427672132075768141552998424219502611893846078689543000618937206816989470992035250478165538203762688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28405271346359047390814062068633117456065289146148628427672132075768141552998424219502611893846078689543000618937206816989470992035250478165538203762688000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (768127879750 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-10187981069850811032520493617597941835294887170708471970218903455777731882650042522186771498418960185171789334135442866286468837866514408201651781756532021 : Int) * 768127879750 + (1 : Int) * 28405271346359047390814062068633117456065289146148628427672132075768141552998424219502611893846078689543000618937206816989470992035250478165538203762688000) * (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 : Int) = (-71315867488696818117505143315463289581088487977082786175100839106083461519425852900545862399432698454131061585614909055932696087112751728393541364141618291 : Int) * 28405271346359047390814062068633117456065289146148628427672132075768141552998424219502611893846078689543000618937206816989470992035250478165538203762688000 * 768127879750 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F02LogY) * q11EdgeS005G015082F02LogP6) / ((1 : Rat) - (q11EdgeS005G015082F02LogY ^ 2))))) + ((q11EdgeS005G015082F02LogUp - q11EdgeS005G015082F02LogDown) / q11EdgeS005G015082F02LogDown)) = N3.frac (-71315867488696818117505143315463289581088487977082786175100839106083461519425852900545862399432698454131061585614909055932696087112751728393541364141618291) (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G015082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (758502576540044142668527353212096489686802002041017147040195177194126094325977209230492718723001673991397874193422118068413913514124883068690366464000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-71315867488696818117505143315463289581088487977082786175100839106083461519425852900545862399432698454131061585614909055932696087112751728393541364141618291 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000) * (758502576540044142668527353212096489686802002041017147040195177194126094325977209230492718723001673991397874193422118068413913514124883068690366464000000000000000000000 : Int) = (1830967244799936270257605789710571277331153537327589698898849667197678374932976796167766865919641313769267054612018575287425839281186889828849357768614908750940976684933 : Int) * 198836899424513331735698434480431822192457024023040398993704924530376990870988969536518283256922550826801004332560447718926296944246753347158767426338816000 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F02LogY) * q11EdgeS005G015082F02LogP6) / ((1 : Rat) - (q11EdgeS005G015082F02LogY ^ 2))))) + ((q11EdgeS005G015082F02LogUp - q11EdgeS005G015082F02LogDown) / q11EdgeS005G015082F02LogDown)) + ((q11EdgeS005G015082F02LogK : Rat) * L2.hi)) = N3.frac (1830967244799936270257605789710571277331153537327589698898849667197678374932976796167766865919641313769267054612018575287425839281186889828849357768614908750940976684933) (758502576540044142668527353212096489686802002041017147040195177194126094325977209230492718723001673991397874193422118068413913514124883068690366464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (758502576540044142668527353212096489686802002041017147040195177194126094325977209230492718723001673991397874193422118068413913514124883068690366464000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2654137029199 : Int) * 758502576540044142668527353212096489686802002041017147040195177194126094325977209230492718723001673991397874193422118068413913514124883068690366464000000000000000000000 ≤ (1830967244257688963454753128626548372374059957981687517614760709021152781187445344958639244176677169895155525111750226754894894453776946618829010641385136658546586312827 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1830967244257688963454753128626548372374059957981687517614760709021152781187445344958639244176677169895155525111750226754894894453776946618829010641385136658546586312827 : Int) * 1099511627776 < ((2654137029199 : Int)+1) * 758502576540044142668527353212096489686802002041017147040195177194126094325977209230492718723001673991397874193422118068413913514124883068690366464000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082F02LogY) * q11EdgeS005G015082F02LogP6) / ((1 : Rat) - (q11EdgeS005G015082F02LogY ^ 2))))) + ((q11EdgeS005G015082F02LogK : Rat) * L2.lo))) = N3.frac (2654137029199) 1099511627776 := root129_rdn_cert (2654137029199 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (758502576540044142668527353212096489686802002041017147040195177194126094325977209230492718723001673991397874193422118068413913514124883068690366464000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2654137029986 : Int)-1) * 758502576540044142668527353212096489686802002041017147040195177194126094325977209230492718723001673991397874193422118068413913514124883068690366464000000000000000000000 < (1830967244799936270257605789710571277331153537327589698898849667197678374932976796167766865919641313769267054612018575287425839281186889828849357768614908750940976684933 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1830967244799936270257605789710571277331153537327589698898849667197678374932976796167766865919641313769267054612018575287425839281186889828849357768614908750940976684933 : Int) * 1099511627776 ≤ (2654137029986 : Int) * 758502576540044142668527353212096489686802002041017147040195177194126094325977209230492718723001673991397874193422118068413913514124883068690366464000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F02LogY) * q11EdgeS005G015082F02LogP6) / ((1 : Rat) - (q11EdgeS005G015082F02LogY ^ 2))))) + ((q11EdgeS005G015082F02LogUp - q11EdgeS005G015082F02LogDown) / q11EdgeS005G015082F02LogDown)) + ((q11EdgeS005G015082F02LogK : Rat) * L2.hi))) = N3.frac (2654137029986) 1099511627776 := root129_rup_cert (2654137029986 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G015082F02LogPositive.lo = N3.frac (2654137029199) (1099511627776) := by simp only [q11EdgeS005G015082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G015082F02LogPositive.hi = N3.frac (1327068514993) (549755813888) := by simp only [q11EdgeS005G015082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2654137029199 : Int) * 1099511627776 = (2654137029199 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082F02LogY) * q11EdgeS005G015082F02LogP6) / ((1 : Rat) - (q11EdgeS005G015082F02LogY ^ 2))))) + ((q11EdgeS005G015082F02LogK : Rat) * L2.lo))) = q11EdgeS005G015082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2654137029986 : Int) * 549755813888 = (1327068514993 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G015082F02LogY * q11EdgeS005G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082F02LogY) * q11EdgeS005G015082F02LogP6) / ((1 : Rat) - (q11EdgeS005G015082F02LogY ^ 2))))) + ((q11EdgeS005G015082F02LogUp - q11EdgeS005G015082F02LogDown) / q11EdgeS005G015082F02LogDown)) + ((q11EdgeS005G015082F02LogK : Rat) * L2.hi))) = q11EdgeS005G015082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G015082F02LogValue : QI := ⟨((2654137029199 : Rat) / 1099511627776), ((1327068514993 : Rat) / 549755813888)⟩
theorem q11EdgeS005G015082F02LogValue_exact : logI q11EdgeS005G015082F02LogArgument = q11EdgeS005G015082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082F02LogArgument q11EdgeS005G015082F02LogK q11EdgeS005G015082F02LogPositive q11EdgeS005G015082F02LogValue q11EdgeS005G015082F02LogK_exact q11EdgeS005G015082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F02LogArgument = N3.frac (1705027202388148295942496516055900841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (152537852429968186100652546025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 152537852429968186100652546025000000 < (1705027202388148295942496516055900841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082F02LogPositive.lo = N3.frac (2654137029199) (1099511627776) := by simp only [q11EdgeS005G015082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082F02LogPositive.hi = N3.frac (1327068514993) (549755813888) := by simp only [q11EdgeS005G015082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082F02LogValue.lo = N3.frac (2654137029199) (1099511627776) := by simp only [q11EdgeS005G015082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082F02LogValue.hi = N3.frac (1327068514993) (549755813888) := by simp only [q11EdgeS005G015082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2654137029199 : Int) * 1099511627776 = (2654137029199 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082F02LogPositive.lo = q11EdgeS005G015082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1327068514993 : Int) * 549755813888 = (1327068514993 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082F02LogPositive.hi = q11EdgeS005G015082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082F02AtanMagnitude : Rat := ((1237315110578550029 : Rat) / 417227179750000000)
def q11EdgeS005G015082F02AtanReduced : Rat := ((417227179750000000 : Rat) / 1237315110578550029)
def q11EdgeS005G015082F02AtanRatio : Rat := ((431593608421449971 : Rat) / 5366487622064200116)
def q11EdgeS005G015082F02AtanDown : Rat := ((88426960863 : Rat) / 1099511627776)
def q11EdgeS005G015082F02AtanUp : Rat := ((2763342527 : Rat) / 34359738368)
def q11EdgeS005G015082F02AtanIndex : Nat := 1
theorem q11EdgeS005G015082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082F02AtanArgument = q11EdgeS005G015082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082F02AtanArgument = N3.frac (1237315110578550029) (417227179750000000) := by simp only [q11EdgeS005G015082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 417227179750000000 ≤ (1237315110578550029 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G015082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082F02AtanMagnitude = N3.frac (1237315110578550029) (417227179750000000) := by simp only [q11EdgeS005G015082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1237315110578550029 : Int) * 417227179750000000 = (1237315110578550029 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082F02AtanArgument = q11EdgeS005G015082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082F02AtanMagnitude = q11EdgeS005G015082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G015082F02AtanMagnitude = N3.frac (1237315110578550029) (417227179750000000) := by simp only [q11EdgeS005G015082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 417227179750000000 < (1237315110578550029 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G015082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1237315110578550029 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1237315110578550029 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 417227179750000000 * (1237315110578550029 : Int) = (417227179750000000 : Int) * 1 * (1237315110578550029 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G015082F02AtanMagnitude) = N3.frac (417227179750000000) (1237315110578550029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G015082F02AtanReduced = N3.frac (417227179750000000) (1237315110578550029) := by simp only [q11EdgeS005G015082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1237315110578550029 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1237315110578550029 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (417227179750000000 : Int) * 1237315110578550029 = (417227179750000000 : Int) * 1237315110578550029 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G015082F02AtanMagnitude) = q11EdgeS005G015082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G015082F02AtanIndex_exact : atIdx q11EdgeS005G015082F02AtanReduced = q11EdgeS005G015082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G015082F02AtanReduced = N3.frac (417227179750000000) (1237315110578550029) := by simp only [q11EdgeS005G015082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1237315110578550029 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1237315110578550029 ≤ (417227179750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1237315110578550029 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (417227179750000000 : Int) * 8 < (3 : Int) * 1237315110578550029 := by decide +kernel
  have hBridge25 : q11EdgeS005G015082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G015082F02AtanIndex]
theorem q11EdgeS005G015082F02AtanRatio_exact : (q11EdgeS005G015082F02AtanReduced - (q11EdgeS005G015082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082F02AtanReduced * ((q11EdgeS005G015082F02AtanIndex : Rat) / 4)) = q11EdgeS005G015082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G015082F02AtanReduced = N3.frac (417227179750000000) (1237315110578550029) := by simp only [q11EdgeS005G015082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G015082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G015082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G015082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1237315110578550029 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4949260442314200116 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((417227179750000000 : Int) * 4 - (1 : Int) * 1237315110578550029) * (4949260442314200116 : Int) = (431593608421449971 : Int) * 1237315110578550029 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082F02AtanReduced - ((q11EdgeS005G015082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (431593608421449971) (4949260442314200116) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1237315110578550029 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1237315110578550029 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (417227179750000000 : Int) * (1 : Int) * (1237315110578550029 : Int) = (104306794937500000 : Int) * 1237315110578550029 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082F02AtanReduced * ((q11EdgeS005G015082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (104306794937500000) (1237315110578550029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1237315110578550029 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1237315110578550029 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1237315110578550029 + (104306794937500000 : Int) * 1) * (1237315110578550029 : Int) = (1341621905516050029 : Int) * 1 * 1237315110578550029 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082F02AtanReduced * ((q11EdgeS005G015082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1341621905516050029) (1237315110578550029) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4949260442314200116 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1237315110578550029 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5366487622064200116 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1341621905516050029 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (431593608421449971 : Int) * 1237315110578550029 * (5366487622064200116 : Int) = (431593608421449971 : Int) * 4949260442314200116 * (1341621905516050029 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082F02AtanReduced - ((q11EdgeS005G015082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082F02AtanReduced * ((q11EdgeS005G015082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (431593608421449971) (5366487622064200116) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082F02AtanRatio = N3.frac (431593608421449971) (5366487622064200116) := by simp only [q11EdgeS005G015082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (5366487622064200116 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5366487622064200116 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (431593608421449971 : Int) * 5366487622064200116 = (431593608421449971 : Int) * 5366487622064200116 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082F02AtanReduced - ((q11EdgeS005G015082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082F02AtanReduced * ((q11EdgeS005G015082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082F02AtanDown_exact : rdn q11EdgeS005G015082F02AtanRatio = q11EdgeS005G015082F02AtanDown := by
  have hBridge1 : q11EdgeS005G015082F02AtanRatio = N3.frac (431593608421449971) (5366487622064200116) := by simp only [q11EdgeS005G015082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5366487622064200116 : Nat) := by decide +kernel
  have hInt3 : (88426960863 : Int) * 5366487622064200116 ≤ (431593608421449971 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (431593608421449971 : Int) * 1099511627776 < ((88426960863 : Int)+1) * 5366487622064200116 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082F02AtanRatio) = N3.frac (88426960863) 1099511627776 := root129_rdn_cert (88426960863 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88426960863 : Int) * 1099511627776 = (88426960863 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082F02AtanRatio) = q11EdgeS005G015082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082F02AtanUp_exact : rup q11EdgeS005G015082F02AtanRatio = q11EdgeS005G015082F02AtanUp := by
  have hBridge1 : q11EdgeS005G015082F02AtanRatio = N3.frac (431593608421449971) (5366487622064200116) := by simp only [q11EdgeS005G015082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5366487622064200116 : Nat) := by decide +kernel
  have hInt3 : ((88426960864 : Int)-1) * 5366487622064200116 < (431593608421449971 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (431593608421449971 : Int) * 1099511627776 ≤ (88426960864 : Int) * 5366487622064200116 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082F02AtanRatio) = N3.frac (88426960864) 1099511627776 := root129_rup_cert (88426960864 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082F02AtanUp = N3.frac (2763342527) (34359738368) := by simp only [q11EdgeS005G015082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88426960864 : Int) * 34359738368 = (2763342527 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082F02AtanRatio) = q11EdgeS005G015082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082F02AtanH0 : Rat := ((992031061989239895788127012475646134115848775573732818084182250041201854900970727048080064445704326326978502878519421667357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G015082F02AtanH1 : Rat := ((819178285915398734449127298507543759937643833940640379248883739736611313624754298076301706712422761 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G015082F02AtanH2 : Rat := ((135421831427523730784082660577386760132735433416588066263476430710648070557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G015082F02AtanH3 : Rat := ((15996070450117911625824054874482388429168266775431 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G015082F02AtanH4 : Rat := ((13227810069093722118425015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G015082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082F02AtanP1 : Rat := ((7819327407466533704769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G015082F02AtanP2 : Rat := ((61141881105157303217196630305651488453343361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G015082F02AtanP3 : Rat := ((478088386669616698400969641799463297260410233195092431011760188609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G015082F02AtanP4 : Rat := ((3738329625077191650231565467411706643409516244312386937953778877891149934662538962776321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G015082F02AtanP5 : Rat := ((29231223295510175930882206744031888183714154931514406264619936482232995242839028052778006198033494621997974849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G015082F02AtanP6 : Rat := ((228568505468356929602723236543222226147710936384457324110980631200452149798825453158822150926064817295665680363634938994119253354881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G015082F02AtanH6_exact : hsum (-q11EdgeS005G015082F02AtanDown ^ 2) 6 0 = q11EdgeS005G015082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge8 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (-7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082F02AtanH5_exact : hsum (-q11EdgeS005G015082F02AtanDown ^ 2) 5 1 = q11EdgeS005G015082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge8 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (-7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7819327407466533704769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH6)) = q11EdgeS005G015082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F02AtanDown ^ 2) 5 0 q11EdgeS005G015082F02AtanH6 q11EdgeS005G015082F02AtanH5 q11EdgeS005G015082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ade54abe121f65cc : q11EdgeS005G015082F02AtanH4 = N3.frac (13227810069093722118425015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanH4_exact : hsum (-q11EdgeS005G015082F02AtanDown ^ 2) 4 2 = q11EdgeS005G015082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge8 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (-7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F02AtanH4 = N3.frac (13227810069093722118425015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ade54abe121f65cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7819327407466533704769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7819327407466533704769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH5) = N3.frac (-7819327407466533704769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7819327407466533704769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13227810069093722118425015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH5)) = N3.frac (13227810069093722118425015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13227810069093722118425015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13227810069093722118425015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH5)) = q11EdgeS005G015082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F02AtanDown ^ 2) 4 1 q11EdgeS005G015082F02AtanH5 q11EdgeS005G015082F02AtanH4 q11EdgeS005G015082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5bce46d2ba57e130 : q11EdgeS005G015082F02AtanH3 = N3.frac (15996070450117911625824054874482388429168266775431) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanH3_exact : hsum (-q11EdgeS005G015082F02AtanDown ^ 2) 3 3 = q11EdgeS005G015082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge8 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (-7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F02AtanH3 = N3.frac (15996070450117911625824054874482388429168266775431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5bce46d2ba57e130
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F02AtanH4 = N3.frac (13227810069093722118425015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ade54abe121f65cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7819327407466533704769 : Int) * (13227810069093722118425015 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11492508646002924916639755056674969578141599615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH4) = N3.frac (-11492508646002924916639755056674969578141599615) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11492508646002924916639755056674969578141599615 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15996070450117911625824054874482388429168266775431 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH4)) = N3.frac (15996070450117911625824054874482388429168266775431) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15996070450117911625824054874482388429168266775431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15996070450117911625824054874482388429168266775431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH4)) = q11EdgeS005G015082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F02AtanDown ^ 2) 3 2 q11EdgeS005G015082F02AtanH4 q11EdgeS005G015082F02AtanH3 q11EdgeS005G015082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_081bb2c17a862718 : q11EdgeS005G015082F02AtanH2 = N3.frac (135421831427523730784082660577386760132735433416588066263476430710648070557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanH2_exact : hsum (-q11EdgeS005G015082F02AtanDown ^ 2) 2 4 = q11EdgeS005G015082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge8 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (-7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F02AtanH2 = N3.frac (135421831427523730784082660577386760132735433416588066263476430710648070557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_081bb2c17a862718
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F02AtanH3 = N3.frac (15996070450117911625824054874482388429168266775431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5bce46d2ba57e130
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7819327407466533704769 : Int) * (15996070450117911625824054874482388429168266775431 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-125078512082372518766249395963593117196165328566918702377449357776730439 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH3) = N3.frac (-125078512082372518766249395963593117196165328566918702377449357776730439) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-125078512082372518766249395963593117196165328566918702377449357776730439 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135421831427523730784082660577386760132735433416588066263476430710648070557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH3)) = N3.frac (135421831427523730784082660577386760132735433416588066263476430710648070557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135421831427523730784082660577386760132735433416588066263476430710648070557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135421831427523730784082660577386760132735433416588066263476430710648070557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH3)) = q11EdgeS005G015082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F02AtanDown ^ 2) 2 3 q11EdgeS005G015082F02AtanH3 q11EdgeS005G015082F02AtanH2 q11EdgeS005G015082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d834cbc00ed7f868 : q11EdgeS005G015082F02AtanH1 = N3.frac (819178285915398734449127298507543759937643833940640379248883739736611313624754298076301706712422761) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanH1_exact : hsum (-q11EdgeS005G015082F02AtanDown ^ 2) 1 5 = q11EdgeS005G015082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge8 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (-7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F02AtanH1 = N3.frac (819178285915398734449127298507543759937643833940640379248883739736611313624754298076301706712422761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d834cbc00ed7f868
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F02AtanH2 = N3.frac (135421831427523730784082660577386760132735433416588066263476430710648070557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_081bb2c17a862718
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7819327407466533704769 : Int) * (135421831427523730784082660577386760132735433416588066263476430710648070557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1058907638050549090985352789244601394799135722223645726909093091647760266930771227512898919386333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH2) = N3.frac (-1058907638050549090985352789244601394799135722223645726909093091647760266930771227512898919386333) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1058907638050549090985352789244601394799135722223645726909093091647760266930771227512898919386333 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819178285915398734449127298507543759937643833940640379248883739736611313624754298076301706712422761 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH2)) = N3.frac (819178285915398734449127298507543759937643833940640379248883739736611313624754298076301706712422761) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819178285915398734449127298507543759937643833940640379248883739736611313624754298076301706712422761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819178285915398734449127298507543759937643833940640379248883739736611313624754298076301706712422761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH2)) = q11EdgeS005G015082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F02AtanDown ^ 2) 1 4 q11EdgeS005G015082F02AtanH2 q11EdgeS005G015082F02AtanH1 q11EdgeS005G015082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3b847bf5715206f : q11EdgeS005G015082F02AtanH0 = N3.frac (992031061989239895788127012475646134115848775573732818084182250041201854900970727048080064445704326326978502878519421667357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanH0_exact : hsum (-q11EdgeS005G015082F02AtanDown ^ 2) 0 6 = q11EdgeS005G015082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge8 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (-7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082F02AtanH0 = N3.frac (992031061989239895788127012475646134115848775573732818084182250041201854900970727048080064445704326326978502878519421667357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3b847bf5715206f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082F02AtanH1 = N3.frac (819178285915398734449127298507543759937643833940640379248883739736611313624754298076301706712422761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d834cbc00ed7f868
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7819327407466533704769 : Int) * (819178285915398734449127298507543759937643833940640379248883739736611313624754298076301706712422761 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2135141074219911229401868745513437501087954665518234355621602226947479575513132884333396567148738775844218330988363282403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH1) = N3.frac (-2135141074219911229401868745513437501087954665518234355621602226947479575513132884333396567148738775844218330988363282403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2135141074219911229401868745513437501087954665518234355621602226947479575513132884333396567148738775844218330988363282403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992031061989239895788127012475646134115848775573732818084182250041201854900970727048080064445704326326978502878519421667357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH1)) = N3.frac (992031061989239895788127012475646134115848775573732818084182250041201854900970727048080064445704326326978502878519421667357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992031061989239895788127012475646134115848775573732818084182250041201854900970727048080064445704326326978502878519421667357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992031061989239895788127012475646134115848775573732818084182250041201854900970727048080064445704326326978502878519421667357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082F02AtanDown ^ 2)) * q11EdgeS005G015082F02AtanH1)) = q11EdgeS005G015082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082F02AtanDown ^ 2) 0 5 q11EdgeS005G015082F02AtanH1 q11EdgeS005G015082F02AtanH0 q11EdgeS005G015082F02AtanH1_exact hBridge33
theorem q11EdgeS005G015082F02AtanP0_exact : (q11EdgeS005G015082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G015082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c920fa8f6ef7557d : q11EdgeS005G015082F02AtanP1 = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanP1_exact : (q11EdgeS005G015082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G015082F02AtanP1 = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c920fa8f6ef7557d
  have hBridge2 : q11EdgeS005G015082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge10 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7819327407466533704769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F02AtanP0 * (q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7819327407466533704769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7819327407466533704769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F02AtanP0 * (q11EdgeS005G015082F02AtanDown ^ 2)) = q11EdgeS005G015082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F02AtanDown ^ 2) 0 q11EdgeS005G015082F02AtanP0 q11EdgeS005G015082F02AtanP1 q11EdgeS005G015082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bcde14eca6d17d04 : q11EdgeS005G015082F02AtanP2 = N3.frac (61141881105157303217196630305651488453343361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanP2_exact : (q11EdgeS005G015082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G015082F02AtanP2 = N3.frac (61141881105157303217196630305651488453343361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bcde14eca6d17d04
  have hBridge2 : q11EdgeS005G015082F02AtanP1 = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c920fa8f6ef7557d
  have hBridge3 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge10 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7819327407466533704769 : Int) * (7819327407466533704769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (61141881105157303217196630305651488453343361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F02AtanP1 * (q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (61141881105157303217196630305651488453343361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61141881105157303217196630305651488453343361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (61141881105157303217196630305651488453343361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F02AtanP1 * (q11EdgeS005G015082F02AtanDown ^ 2)) = q11EdgeS005G015082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F02AtanDown ^ 2) 1 q11EdgeS005G015082F02AtanP1 q11EdgeS005G015082F02AtanP2 q11EdgeS005G015082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2247fc83ebc0cead : q11EdgeS005G015082F02AtanP3 = N3.frac (478088386669616698400969641799463297260410233195092431011760188609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanP3_exact : (q11EdgeS005G015082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G015082F02AtanP3 = N3.frac (478088386669616698400969641799463297260410233195092431011760188609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2247fc83ebc0cead
  have hBridge2 : q11EdgeS005G015082F02AtanP2 = N3.frac (61141881105157303217196630305651488453343361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bcde14eca6d17d04
  have hBridge3 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge10 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61141881105157303217196630305651488453343361 : Int) * (7819327407466533704769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (478088386669616698400969641799463297260410233195092431011760188609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F02AtanP2 * (q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (478088386669616698400969641799463297260410233195092431011760188609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478088386669616698400969641799463297260410233195092431011760188609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (478088386669616698400969641799463297260410233195092431011760188609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F02AtanP2 * (q11EdgeS005G015082F02AtanDown ^ 2)) = q11EdgeS005G015082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F02AtanDown ^ 2) 2 q11EdgeS005G015082F02AtanP2 q11EdgeS005G015082F02AtanP3 q11EdgeS005G015082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d560d9aaf62c503 : q11EdgeS005G015082F02AtanP4 = N3.frac (3738329625077191650231565467411706643409516244312386937953778877891149934662538962776321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanP4_exact : (q11EdgeS005G015082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G015082F02AtanP4 = N3.frac (3738329625077191650231565467411706643409516244312386937953778877891149934662538962776321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d560d9aaf62c503
  have hBridge2 : q11EdgeS005G015082F02AtanP3 = N3.frac (478088386669616698400969641799463297260410233195092431011760188609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2247fc83ebc0cead
  have hBridge3 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge10 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (478088386669616698400969641799463297260410233195092431011760188609 : Int) * (7819327407466533704769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3738329625077191650231565467411706643409516244312386937953778877891149934662538962776321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F02AtanP3 * (q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (3738329625077191650231565467411706643409516244312386937953778877891149934662538962776321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3738329625077191650231565467411706643409516244312386937953778877891149934662538962776321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3738329625077191650231565467411706643409516244312386937953778877891149934662538962776321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F02AtanP3 * (q11EdgeS005G015082F02AtanDown ^ 2)) = q11EdgeS005G015082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F02AtanDown ^ 2) 3 q11EdgeS005G015082F02AtanP3 q11EdgeS005G015082F02AtanP4 q11EdgeS005G015082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1da1f6bd12e4c03c : q11EdgeS005G015082F02AtanP5 = N3.frac (29231223295510175930882206744031888183714154931514406264619936482232995242839028052778006198033494621997974849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanP5_exact : (q11EdgeS005G015082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G015082F02AtanP5 = N3.frac (29231223295510175930882206744031888183714154931514406264619936482232995242839028052778006198033494621997974849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1da1f6bd12e4c03c
  have hBridge2 : q11EdgeS005G015082F02AtanP4 = N3.frac (3738329625077191650231565467411706643409516244312386937953778877891149934662538962776321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d560d9aaf62c503
  have hBridge3 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge10 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3738329625077191650231565467411706643409516244312386937953778877891149934662538962776321 : Int) * (7819327407466533704769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (29231223295510175930882206744031888183714154931514406264619936482232995242839028052778006198033494621997974849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F02AtanP4 * (q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (29231223295510175930882206744031888183714154931514406264619936482232995242839028052778006198033494621997974849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29231223295510175930882206744031888183714154931514406264619936482232995242839028052778006198033494621997974849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (29231223295510175930882206744031888183714154931514406264619936482232995242839028052778006198033494621997974849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F02AtanP4 * (q11EdgeS005G015082F02AtanDown ^ 2)) = q11EdgeS005G015082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F02AtanDown ^ 2) 4 q11EdgeS005G015082F02AtanP4 q11EdgeS005G015082F02AtanP5 q11EdgeS005G015082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1203f44f62789208 : q11EdgeS005G015082F02AtanP6 = N3.frac (228568505468356929602723236543222226147710936384457324110980631200452149798825453158822150926064817295665680363634938994119253354881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanP6_exact : (q11EdgeS005G015082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G015082F02AtanP6 = N3.frac (228568505468356929602723236543222226147710936384457324110980631200452149798825453158822150926064817295665680363634938994119253354881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1203f44f62789208
  have hBridge2 : q11EdgeS005G015082F02AtanP5 = N3.frac (29231223295510175930882206744031888183714154931514406264619936482232995242839028052778006198033494621997974849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1da1f6bd12e4c03c
  have hBridge3 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88426960863 : Int) * (88426960863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7819327407466533704769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082F02AtanDown ^ 2) = (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanDown) := pow_two q11EdgeS005G015082F02AtanDown
  have hBridge10 : (q11EdgeS005G015082F02AtanDown ^ 2) = N3.frac (7819327407466533704769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29231223295510175930882206744031888183714154931514406264619936482232995242839028052778006198033494621997974849 : Int) * (7819327407466533704769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (228568505468356929602723236543222226147710936384457324110980631200452149798825453158822150926064817295665680363634938994119253354881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082F02AtanP5 * (q11EdgeS005G015082F02AtanDown ^ 2)) = N3.frac (228568505468356929602723236543222226147710936384457324110980631200452149798825453158822150926064817295665680363634938994119253354881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228568505468356929602723236543222226147710936384457324110980631200452149798825453158822150926064817295665680363634938994119253354881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (228568505468356929602723236543222226147710936384457324110980631200452149798825453158822150926064817295665680363634938994119253354881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082F02AtanP5 * (q11EdgeS005G015082F02AtanDown ^ 2)) = q11EdgeS005G015082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082F02AtanDown ^ 2) 5 q11EdgeS005G015082F02AtanP5 q11EdgeS005G015082F02AtanP6 q11EdgeS005G015082F02AtanP5_exact hBridge19
def q11EdgeS005G015082F02AtanSeries : QI := ⟨((1378646667134167264570282188455836898291306942165302536153586663988443988900795726819691642546302239515197614001253616059491439133139043405651759821482614731553 : Rat) / (5005 * 2 ^ 520)), ((1378646667149807179010695154469669941463829281242037865892700947826194974134439371705082356487790150983698991108768865757209205789787076853295344159041104235743 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G015082F02AtanShifted : QI := ⟨((532834374719215404943382740624724949647054104611430823859379824940941942509322620496701837774876749815564756340234135113553856553827766238223151434674173143637516675569114961 : Rat) / (477313995361328125 * 2 ^ 520)), ((532834374720706943417920711959448111801824646048211534345939483708162270726606149253665029529636841598075016741867000041358720931341880154822365977778065594587369906197799087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G015082F02AtanPositive : QI := ⟨((2040651511774903826579075802247818383412556777722002527641591885922128524182805145480624520214795086344889075035672232670888969675295019334855830908734705976910954508485091153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2040651511776395365061805433578801640597035326375094305006573691409571622035770610886248286795057876200994718843350672751963927979838352329155611636344676623976762379406188719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G015082F02AtanValue : QI := ⟨((1369514888593 : Rat) / 1099511627776), ((1369514888595 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7c4b28f12af5e958 : q11EdgeS005G015082F02AtanSeries.lo = N3.frac (1378646667134167264570282188455836898291306942165302536153586663988443988900795726819691642546302239515197614001253616059491439133139043405651759821482614731553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_906386f18a0c45bf : q11EdgeS005G015082F02AtanSeries.hi = N3.frac (1378646667149807179010695154469669941463829281242037865892700947826194974134439371705082356487790150983698991108768865757209205789787076853295344159041104235743) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanSeries_exact : atser q11EdgeS005G015082F02AtanRatio = q11EdgeS005G015082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082F02AtanRatio q11EdgeS005G015082F02AtanDown q11EdgeS005G015082F02AtanUp q11EdgeS005G015082F02AtanH0 q11EdgeS005G015082F02AtanP6 q11EdgeS005G015082F02AtanSeries
    q11EdgeS005G015082F02AtanDown_exact q11EdgeS005G015082F02AtanUp_exact q11EdgeS005G015082F02AtanH0_exact q11EdgeS005G015082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F02AtanDown = N3.frac (88426960863) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082F02AtanUp = N3.frac (2763342527) (34359738368) := by simp only [q11EdgeS005G015082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082F02AtanH0 = N3.frac (992031061989239895788127012475646134115848775573732818084182250041201854900970727048080064445704326326978502878519421667357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3b847bf5715206f
  have hBridge7 : q11EdgeS005G015082F02AtanP6 = N3.frac (228568505468356929602723236543222226147710936384457324110980631200452149798825453158822150926064817295665680363634938994119253354881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1203f44f62789208
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (88426960863 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G015082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (88426960863 : Int) * (992031061989239895788127012475646134115848775573732818084182250041201854900970727048080064445704326326978502878519421667357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (87722291893402843191974905872257073442099408785684942275548682463752636560811143221389231378030814252585508615081169743164771643649091 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanH0) = N3.frac (87722291893402843191974905872257073442099408785684942275548682463752636560811143221389231378030814252585508615081169743164771643649091) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (88426960863 : Int) * (228568505468356929602723236543222226147710936384457324110980631200452149798825453158822150926064817295665680363634938994119253354881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (20211618287564799698894853776028203199475370228705490520655390543713418958164951669843406063116612805605074617047414358852375803566843637022303 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanP6) = N3.frac (20211618287564799698894853776028203199475370228705490520655390543713418958164951669843406063116612805605074617047414358852375803566843637022303) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (20211618287564799698894853776028203199475370228705490520655390543713418958164951669843406063116612805605074617047414358852375803566843637022303 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (20211618287564799698894853776028203199475370228705490520655390543713418958164951669843406063116612805605074617047414358852375803566843637022303 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanP6) / (13 : Rat)) = N3.frac (20211618287564799698894853776028203199475370228705490520655390543713418958164951669843406063116612805605074617047414358852375803566843637022303) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((87722291893402843191974905872257073442099408785684942275548682463752636560811143221389231378030814252585508615081169743164771643649091 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (20211618287564799698894853776028203199475370228705490520655390543713418958164951669843406063116612805605074617047414358852375803566843637022303 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1378646667134167264570282188455836898291306942165302536153586663988443988900795726819691642546302239515197614001253616059491439133139043405651759821482614731553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanH0) - ((q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanP6) / (13 : Rat))) = N3.frac (1378646667134167264570282188455836898291306942165302536153586663988443988900795726819691642546302239515197614001253616059491439133139043405651759821482614731553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((87722291893402843191974905872257073442099408785684942275548682463752636560811143221389231378030814252585508615081169743164771643649091 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (20211618287564799698894853776028203199475370228705490520655390543713418958164951669843406063116612805605074617047414358852375803566843637022303 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1378646667134182827516363613351605047328714483881766132188662767216144893551514386152289429559088018937866213793113931966946565642195359735020506291083121904863 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanH0) + ((q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanP6) / (13 : Rat))) = N3.frac (1378646667134182827516363613351605047328714483881766132188662767216144893551514386152289429559088018937866213793113931966946565642195359735020506291083121904863) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2763342527 : Int) * 1099511627776 - (88426960863 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G015082F02AtanUp - q11EdgeS005G015082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1378646667134182827516363613351605047328714483881766132188662767216144893551514386152289429559088018937866213793113931966946565642195359735020506291083121904863 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1378646667149807179010695154469669941463829281242037865892700947826194974134439371705082356487790150983698991108768865757209205789787076853295344159041104235743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanH0) + ((q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G015082F02AtanUp - q11EdgeS005G015082F02AtanDown)) = N3.frac (1378646667149807179010695154469669941463829281242037865892700947826194974134439371705082356487790150983698991108768865757209205789787076853295344159041104235743) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G015082F02AtanSeries.lo = N3.frac (1378646667134167264570282188455836898291306942165302536153586663988443988900795726819691642546302239515197614001253616059491439133139043405651759821482614731553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c4b28f12af5e958
  have hBridge52 : q11EdgeS005G015082F02AtanSeries.hi = N3.frac (1378646667149807179010695154469669941463829281242037865892700947826194974134439371705082356487790150983698991108768865757209205789787076853295344159041104235743) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_906386f18a0c45bf
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1378646667134167264570282188455836898291306942165302536153586663988443988900795726819691642546302239515197614001253616059491439133139043405651759821482614731553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1378646667134167264570282188455836898291306942165302536153586663988443988900795726819691642546302239515197614001253616059491439133139043405651759821482614731553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanH0) - ((q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanP6) / (13 : Rat))) = q11EdgeS005G015082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1378646667149807179010695154469669941463829281242037865892700947826194974134439371705082356487790150983698991108768865757209205789787076853295344159041104235743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1378646667149807179010695154469669941463829281242037865892700947826194974134439371705082356487790150983698991108768865757209205789787076853295344159041104235743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanH0) + ((q11EdgeS005G015082F02AtanDown * q11EdgeS005G015082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G015082F02AtanUp - q11EdgeS005G015082F02AtanDown)) = q11EdgeS005G015082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8f6dd95fadf05edf : q11EdgeS005G015082F02AtanShifted.lo = N3.frac (532834374719215404943382740624724949647054104611430823859379824940941942509322620496701837774876749815564756340234135113553856553827766238223151434674173143637516675569114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f46f169ce06b1b6 : q11EdgeS005G015082F02AtanShifted.hi = N3.frac (532834374720706943417920711959448111801824646048211534345939483708162270726606149253665029529636841598075016741867000041358720931341880154822365977778065594587369906197799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanShifted_exact : atanS q11EdgeS005G015082F02AtanReduced = q11EdgeS005G015082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082F02AtanReduced q11EdgeS005G015082F02AtanRatio q11EdgeS005G015082F02AtanIndex q11EdgeS005G015082F02AtanSeries q11EdgeS005G015082F02AtanShifted
    q11EdgeS005G015082F02AtanIndex_exact q11EdgeS005G015082F02AtanRatio_exact q11EdgeS005G015082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082F02AtanSeries.lo = N3.frac (1378646667134167264570282188455836898291306942165302536153586663988443988900795726819691642546302239515197614001253616059491439133139043405651759821482614731553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c4b28f12af5e958
  have hBridge9 : q11EdgeS005G015082F02AtanSeries.hi = N3.frac (1378646667149807179010695154469669941463829281242037865892700947826194974134439371705082356487790150983698991108768865757209205789787076853295344159041104235743) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_906386f18a0c45bf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1378646667134167264570282188455836898291306942165302536153586663988443988900795726819691642546302239515197614001253616059491439133139043405651759821482614731553 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (532834374719215404943382740624724949647054104611430823859379824940941942509322620496701837774876749815564756340234135113553856553827766238223151434674173143637516675569114961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G015082F02AtanSeries.lo) = N3.frac (532834374719215404943382740624724949647054104611430823859379824940941942509322620496701837774876749815564756340234135113553856553827766238223151434674173143637516675569114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1378646667149807179010695154469669941463829281242037865892700947826194974134439371705082356487790150983698991108768865757209205789787076853295344159041104235743 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (532834374720706943417920711959448111801824646048211534345939483708162270726606149253665029529636841598075016741867000041358720931341880154822365977778065594587369906197799087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G015082F02AtanSeries.hi) = N3.frac (532834374720706943417920711959448111801824646048211534345939483708162270726606149253665029529636841598075016741867000041358720931341880154822365977778065594587369906197799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082F02AtanShifted.lo = N3.frac (532834374719215404943382740624724949647054104611430823859379824940941942509322620496701837774876749815564756340234135113553856553827766238223151434674173143637516675569114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f6dd95fadf05edf
  have hBridge21 : q11EdgeS005G015082F02AtanShifted.hi = N3.frac (532834374720706943417920711959448111801824646048211534345939483708162270726606149253665029529636841598075016741867000041358720931341880154822365977778065594587369906197799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f46f169ce06b1b6
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (532834374719215404943382740624724949647054104611430823859379824940941942509322620496701837774876749815564756340234135113553856553827766238223151434674173143637516675569114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (532834374719215404943382740624724949647054104611430823859379824940941942509322620496701837774876749815564756340234135113553856553827766238223151434674173143637516675569114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G015082F02AtanSeries.lo) = q11EdgeS005G015082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (532834374720706943417920711959448111801824646048211534345939483708162270726606149253665029529636841598075016741867000041358720931341880154822365977778065594587369906197799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (532834374720706943417920711959448111801824646048211534345939483708162270726606149253665029529636841598075016741867000041358720931341880154822365977778065594587369906197799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G015082F02AtanSeries.hi) = q11EdgeS005G015082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_215f85bae0c58165 : q11EdgeS005G015082F02AtanPositive.lo = N3.frac (2040651511774903826579075802247818383412556777722002527641591885922128524182805145480624520214795086344889075035672232670888969675295019334855830908734705976910954508485091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_570997751ee32bb4 : q11EdgeS005G015082F02AtanPositive.hi = N3.frac (2040651511776395365061805433578801640597035326375094305006573691409571622035770610886248286795057876200994718843350672751963927979838352329155611636344676623976762379406188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082F02AtanPositive_exact : atanP q11EdgeS005G015082F02AtanMagnitude = q11EdgeS005G015082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082F02AtanMagnitude q11EdgeS005G015082F02AtanReduced q11EdgeS005G015082F02AtanShifted q11EdgeS005G015082F02AtanPositive
    q11EdgeS005G015082F02AtanReduced_exact q11EdgeS005G015082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F02AtanMagnitude = N3.frac (1237315110578550029) (417227179750000000) := by simp only [q11EdgeS005G015082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 417227179750000000 < (1237315110578550029 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G015082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G015082F02AtanShifted.lo = N3.frac (532834374719215404943382740624724949647054104611430823859379824940941942509322620496701837774876749815564756340234135113553856553827766238223151434674173143637516675569114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f6dd95fadf05edf
  have hBridge24 : q11EdgeS005G015082F02AtanShifted.hi = N3.frac (532834374720706943417920711959448111801824646048211534345939483708162270726606149253665029529636841598075016741867000041358720931341880154822365977778065594587369906197799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f46f169ce06b1b6
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (532834374720706943417920711959448111801824646048211534345939483708162270726606149253665029529636841598075016741867000041358720931341880154822365977778065594587369906197799087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2040651511774903826579075802247818383412556777722002527641591885922128524182805145480624520214795086344889075035672232670888969675295019334855830908734705976910954508485091153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082F02AtanShifted.hi) = N3.frac (2040651511774903826579075802247818383412556777722002527641591885922128524182805145480624520214795086344889075035672232670888969675295019334855830908734705976910954508485091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (532834374719215404943382740624724949647054104611430823859379824940941942509322620496701837774876749815564756340234135113553856553827766238223151434674173143637516675569114961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2040651511776395365061805433578801640597035326375094305006573691409571622035770610886248286795057876200994718843350672751963927979838352329155611636344676623976762379406188719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082F02AtanShifted.lo) = N3.frac (2040651511776395365061805433578801640597035326375094305006573691409571622035770610886248286795057876200994718843350672751963927979838352329155611636344676623976762379406188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G015082F02AtanPositive.lo = N3.frac (2040651511774903826579075802247818383412556777722002527641591885922128524182805145480624520214795086344889075035672232670888969675295019334855830908734705976910954508485091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_215f85bae0c58165
  have hBridge46 : q11EdgeS005G015082F02AtanPositive.hi = N3.frac (2040651511776395365061805433578801640597035326375094305006573691409571622035770610886248286795057876200994718843350672751963927979838352329155611636344676623976762379406188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_570997751ee32bb4
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2040651511774903826579075802247818383412556777722002527641591885922128524182805145480624520214795086344889075035672232670888969675295019334855830908734705976910954508485091153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2040651511774903826579075802247818383412556777722002527641591885922128524182805145480624520214795086344889075035672232670888969675295019334855830908734705976910954508485091153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G015082F02AtanShifted.hi) = q11EdgeS005G015082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2040651511776395365061805433578801640597035326375094305006573691409571622035770610886248286795057876200994718843350672751963927979838352329155611636344676623976762379406188719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2040651511776395365061805433578801640597035326375094305006573691409571622035770610886248286795057876200994718843350672751963927979838352329155611636344676623976762379406188719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G015082F02AtanShifted.lo) = q11EdgeS005G015082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G015082F02AtanValue_exact : atanI q11EdgeS005G015082F02AtanArgument = q11EdgeS005G015082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082F02AtanArgument q11EdgeS005G015082F02AtanMagnitude q11EdgeS005G015082F02AtanPositive q11EdgeS005G015082F02AtanValue
    q11EdgeS005G015082F02AtanMagnitude_exact q11EdgeS005G015082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F02AtanArgument = N3.frac (1237315110578550029) (417227179750000000) := by simp only [q11EdgeS005G015082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 417227179750000000 ≤ (1237315110578550029 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G015082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082F02AtanPositive.lo = N3.frac (2040651511774903826579075802247818383412556777722002527641591885922128524182805145480624520214795086344889075035672232670888969675295019334855830908734705976910954508485091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_215f85bae0c58165
  have hBridge10 : q11EdgeS005G015082F02AtanPositive.hi = N3.frac (2040651511776395365061805433578801640597035326375094305006573691409571622035770610886248286795057876200994718843350672751963927979838352329155611636344676623976762379406188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_570997751ee32bb4
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1369514888593 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2040651511774903826579075802247818383412556777722002527641591885922128524182805145480624520214795086344889075035672232670888969675295019334855830908734705976910954508485091153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1203969015379943277933708803701472197183072827022995415539049438983072201050512032503014803095140207817614479797117379274176184875122554766713620278941879830328577462766665728 rfl
  have hInt13 : (2040651511774903826579075802247818383412556777722002527641591885922128524182805145480624520214795086344889075035672232670888969675295019334855830908734705976910954508485091153 : Int) * 1099511627776 < ((1369514888593 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 434362983872075728007892639560741178501356517021558511597337890749042764050027582216061878113974822836404305608726436265937052026093084456477307779540808169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G015082F02AtanPositive.lo) = N3.frac (1369514888593) 1099511627776 := root129_rdn_cert (1369514888593 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1369514888595 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2040651511776395365061805433578801640597035326375094305006573691409571622035770610886248286795057876200994718843350672751963927979838352329155611636344676623976762379406188719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1205600921164526480429877889947714572813595948670578500524631757741066812800776115080947150415762412364572035514482381033832144864866952677835184423365602179257458715938258943 rfl
  have hInt17 : (2040651511776395365061805433578801640597035326375094305006573691409571622035770610886248286795057876200994718843350672751963927979838352329155611636344676623976762379406188719 : Int) * 1099511627776 ≤ (1369514888595 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 432731078087492525511723553314498802870833395373975426611755571991048152299763499638129530793352618289446749891361434506281092036348686545355743635117085820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G015082F02AtanPositive.hi) = N3.frac (1369514888595) 1099511627776 := root129_rup_cert (1369514888595 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G015082F02AtanValue.lo = N3.frac (1369514888593) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G015082F02AtanValue.hi = N3.frac (1369514888595) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1369514888593 : Int) * 1099511627776 = (1369514888593 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G015082F02AtanPositive.lo) = q11EdgeS005G015082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1369514888595 : Int) * 1099511627776 = (1369514888595 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G015082F02AtanPositive.hi) = q11EdgeS005G015082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G015082F02 : EV := ⟨⟨((2183931645549 : Rat) / 1099511627776), ((1091965823399 : Rat) / 549755813888)⟩, ⟨((2654137029199 : Rat) / 2199023255552), ((1327068514993 : Rat) / 1099511627776)⟩, ⟨((1369514888593 : Rat) / 1099511627776), ((1369514888595 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G015082F02AtU_exact : edge q11EdgeS005G015082F02U q11EdgeS005G015082Y = q11EdgeS005G015082F02 := by
  refine q11Edge082_exact q11EdgeS005G015082F02U q11EdgeS005G015082Y q11EdgeS005G015082F02LogArgument q11EdgeS005G015082F02AtanArgument q11EdgeS005G015082F02LogValue q11EdgeS005G015082F02AtanValue q11EdgeS005G015082F02
    q11EdgeS005G015082F02LogArgument_exact q11EdgeS005G015082F02AtanArgument_exact q11EdgeS005G015082F02LogValue_exact q11EdgeS005G015082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082F02U = N3.frac (1237315110578550029) (390560945858605000) := by simp only [q11EdgeS005G015082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 390560945858605000 ≤ (1237315110578550029 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G015082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082F02LogValue.lo = N3.frac (2654137029199) (1099511627776) := by simp only [q11EdgeS005G015082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082F02LogValue.hi = N3.frac (1327068514993) (549755813888) := by simp only [q11EdgeS005G015082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2654137029199 : Int) * (2199023255552 : Int) = (2654137029199 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.lo) = N3.frac (2654137029199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1327068514993 : Int) * (1099511627776 : Int) = (1327068514993 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.hi) = N3.frac (1327068514993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082F02AtanValue.lo = N3.frac (1369514888593) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082F02AtanValue.hi = N3.frac (1369514888595) (1099511627776) := by simp only [q11EdgeS005G015082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2654137029199 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (455113773647 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.lo) - (1 : Rat)) = N3.frac (455113773647) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1237315110578550029 : Int) * (455113773647 : Int) * (858852602653457978973224960000 : Int) = (563119149165858993111771285763 : Int) * 390560945858605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.lo) - (1 : Rat))) = N3.frac (563119149165858993111771285763) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (1369514888593 : Int) * (5367828766584112368582656 : Int) = (7142485432416160444896875 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082F02AtanValue.lo) = N3.frac (7142485432416160444896875) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((563119149165858993111771285763 : Int) * 5367828766584112368582656 + (7142485432416160444896875 : Int) * 858852602653457978973224960000) * (858852602653457978973224960000 : Int) = (1705916818352444664295271285763 : Int) * 858852602653457978973224960000 * 5367828766584112368582656 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F02AtanValue.lo)) = N3.frac (1705916818352444664295271285763) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1327068514993 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (227556887217 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.hi) - (1 : Rat)) = N3.frac (227556887217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1237315110578550029 : Int) * (227556887217 : Int) * (429426301326728989486612480000 : Int) = (281559575069812992568545079293 : Int) * 390560945858605000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.hi) - (1 : Rat))) = N3.frac (281559575069812992568545079293) (429426301326728989486612480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (1369514888595 : Int) * (5367828766584112368582656 : Int) = (7142485432426591124390625 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082F02AtanValue.hi) = N3.frac (7142485432426591124390625) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (429426301326728989486612480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((281559575069812992568545079293 : Int) * 5367828766584112368582656 + (7142485432426591124390625 : Int) * 429426301326728989486612480000) * (429426301326728989486612480000 : Int) = (852958409663940282519795079293 : Int) * 429426301326728989486612480000 * 5367828766584112368582656 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F02AtanValue.hi)) = N3.frac (852958409663940282519795079293) (429426301326728989486612480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (858852602653457978973224960000 : Nat) := by decide +kernel
  have hInt79 : (2183931645549 : Int) * 858852602653457978973224960000 ≤ (1705916818352444664295271285763 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1705916818352444664295271285763 : Int) * 1099511627776 < ((2183931645549 : Int)+1) * 858852602653457978973224960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F02AtanValue.lo))) = N3.frac (2183931645549) 1099511627776 := root129_rdn_cert (2183931645549 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (429426301326728989486612480000 : Nat) := by decide +kernel
  have hInt83 : ((2183931646798 : Int)-1) * 429426301326728989486612480000 < (852958409663940282519795079293 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (852958409663940282519795079293 : Int) * 1099511627776 ≤ (2183931646798 : Int) * 429426301326728989486612480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F02AtanValue.hi))) = N3.frac (2183931646798) 1099511627776 := root129_rup_cert (2183931646798 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082F02.g.lo = N3.frac (2183931645549) (1099511627776) := by simp only [q11EdgeS005G015082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2183931645549 : Int) * 1099511627776 = (2183931645549 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F02AtanValue.lo))) = q11EdgeS005G015082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082F02.g.hi = N3.frac (1091965823399) (549755813888) := by simp only [q11EdgeS005G015082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2183931646798 : Int) * 549755813888 = (1091965823399 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082F02AtanValue.hi))) = q11EdgeS005G015082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082F02.l.lo = N3.frac (2654137029199) (2199023255552) := by simp only [q11EdgeS005G015082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2654137029199 : Int) * 2199023255552 = (2654137029199 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.lo) = q11EdgeS005G015082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082F02.l.hi = N3.frac (1327068514993) (1099511627776) := by simp only [q11EdgeS005G015082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1327068514993 : Int) * 1099511627776 = (1327068514993 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082F02LogValue.hi) = q11EdgeS005G015082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082F02.a.lo = N3.frac (1369514888593) (1099511627776) := by simp only [q11EdgeS005G015082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1369514888593 : Int) * 1099511627776 = (1369514888593 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082F02AtanValue.lo = q11EdgeS005G015082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082F02.a.hi = N3.frac (1369514888595) (1099511627776) := by simp only [q11EdgeS005G015082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1369514888595 : Int) * 1099511627776 = (1369514888595 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082F02AtanValue.hi = q11EdgeS005G015082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082F02_exact : edge (q11EdgeS005G015082X + frequencyEdge 2) q11EdgeS005G015082Y = q11EdgeS005G015082F02 := by
  rw [q11EdgeS005G015082F02U_exact]
  exact q11EdgeS005G015082F02AtU_exact

end Li2Lean.P0.Q11Data
end
