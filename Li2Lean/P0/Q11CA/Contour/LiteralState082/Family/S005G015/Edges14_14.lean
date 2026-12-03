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

def q11EdgeS005G015082E0U : Rat := ((260912745932037529 : Rat) / 390560945858605000)
def q11EdgeS005G015082E0LogArgument : Rat := ((242153980511934776200008165464425841 : Rat) / 152537852429968186100652546025000000)
def q11EdgeS005G015082E0AtanArgument : Rat := ((260912745932037529 : Rat) / 417227179750000000)
theorem q11EdgeS005G015082E0U_exact : q11EdgeS005G015082X = q11EdgeS005G015082E0U := by
  have hBridge1 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E0U = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260912745932037529 : Int) * 390560945858605000 = (260912745932037529 : Int) * 390560945858605000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082X = q11EdgeS005G015082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G015082E0LogArgument_exact : q11EdgeS005G015082E0U ^ 2 + q11EdgeS005G015082Y ^ 2 = q11EdgeS005G015082E0LogArgument := by
  have hBridge1 : q11EdgeS005G015082E0U = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260912745932037529 : Int) * (260912745932037529 : Int) * (152537852429968186100652546025000000 : Int) = (68075460989795966137508165464425841 : Int) * 390560945858605000 * 390560945858605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E0U * q11EdgeS005G015082E0U) = N3.frac (68075460989795966137508165464425841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0U ^ 2) = (q11EdgeS005G015082E0U * q11EdgeS005G015082E0U) := pow_two q11EdgeS005G015082E0U
  have hBridge8 : (q11EdgeS005G015082E0U ^ 2) = N3.frac (68075460989795966137508165464425841) (152537852429968186100652546025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68075460989795966137508165464425841 : Int) * 6101514097198727444026101841 + (6963140780885552402500000000 : Int) * 152537852429968186100652546025000000) * (152537852429968186100652546025000000 : Int) = (242153980511934776200008165464425841 : Int) * 152537852429968186100652546025000000 * 6101514097198727444026101841 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G015082E0U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = N3.frac (242153980511934776200008165464425841) (152537852429968186100652546025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G015082E0LogArgument = N3.frac (242153980511934776200008165464425841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (242153980511934776200008165464425841 : Int) * 152537852429968186100652546025000000 = (242153980511934776200008165464425841 : Int) * 152537852429968186100652546025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G015082E0U ^ 2) + (q11EdgeS005G015082Y ^ 2)) = q11EdgeS005G015082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G015082E0AtanArgument_exact : q11EdgeS005G015082E0U / q11EdgeS005G015082Y = q11EdgeS005G015082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G015082E0U = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (83445435950000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (260912745932037529 : Int) * 78112189171721 * (417227179750000000 : Int) = (260912745932037529 : Int) * 390560945858605000 * (83445435950000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E0U / q11EdgeS005G015082Y) = N3.frac (260912745932037529) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G015082E0AtanArgument = N3.frac (260912745932037529) (417227179750000000) := by simp only [q11EdgeS005G015082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (260912745932037529 : Int) * 417227179750000000 = (260912745932037529 : Int) * 417227179750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082E0U / q11EdgeS005G015082Y) = q11EdgeS005G015082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G015082E0LogK : Int := 1
def q11EdgeS005G015082E0LogDown : Rat := ((54546116145 : Rat) / 68719476736)
def q11EdgeS005G015082E0LogUp : Rat := ((872737858321 : Rat) / 1099511627776)
def q11EdgeS005G015082E0LogY : Rat := ((-14173360591 : Rat) / 123265592881)
theorem q11EdgeS005G015082E0LogK_exact : logRed q11EdgeS005G015082E0LogArgument = q11EdgeS005G015082E0LogK := by
  have hBridge1 : q11EdgeS005G015082E0LogArgument = N3.frac (242153980511934776200008165464425841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (152537852429968186100652546025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-2171967461489605045934845332464239 : Int) * 242153980511934776200008165464425841 + (3448000335415630586691926008110072 : Int) * 152537852429968186100652546025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G015082E0LogArgument.num = (242153980511934776200008165464425841 : Int) ∧ q11EdgeS005G015082E0LogArgument.den = (152537852429968186100652546025000000 : Nat) := N3.canonical hInt2 (-2171967461489605045934845332464239) (3448000335415630586691926008110072) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 117 ≤ 242153980511934776200008165464425841 := by decide +kernel
  have hInt6 : (242153980511934776200008165464425841 : Nat) < 2 ^ (117 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 242153980511934776200008165464425841 = 117 := N3.log2 hInt5 hInt6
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
  have hInt21 : (242153980511934776200008165464425841 : Int) * 1 * (305075704859936372201305092050000000 : Int) = (242153980511934776200008165464425841 : Int) * 152537852429968186100652546025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082E0LogArgument / pow2z (1 : Int)) = N3.frac (242153980511934776200008165464425841) (305075704859936372201305092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (242153980511934776200008165464425841 : Int) * 3 ≤ (4 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G015082E0LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (305075704859936372201305092050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 305075704859936372201305092050000000 ≤ (242153980511934776200008165464425841 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G015082E0LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (117 : Int) - 116 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G015082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G015082E0LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 242153980511934776200008165464425841 : Int) - (Nat.log2 152537852429968186100652546025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G015082E0LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G015082E0LogDown_exact : rdn (q11EdgeS005G015082E0LogArgument / pow2z q11EdgeS005G015082E0LogK) = q11EdgeS005G015082E0LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G015082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G015082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E0LogArgument = N3.frac (242153980511934776200008165464425841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (305075704859936372201305092050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (242153980511934776200008165464425841 : Int) * 1 * (305075704859936372201305092050000000 : Int) = (242153980511934776200008165464425841 : Int) * 152537852429968186100652546025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E0LogArgument / pow2z q11EdgeS005G015082E0LogK) = N3.frac (242153980511934776200008165464425841) (305075704859936372201305092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (305075704859936372201305092050000000 : Nat) := by decide +kernel
  have hInt17 : (872737858320 : Int) * 305075704859936372201305092050000000 ≤ (242153980511934776200008165464425841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (242153980511934776200008165464425841 : Int) * 1099511627776 < ((872737858320 : Int)+1) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G015082E0LogArgument / pow2z q11EdgeS005G015082E0LogK)) = N3.frac (872737858320) 1099511627776 := root129_rdn_cert (872737858320 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082E0LogDown = N3.frac (54546116145) (68719476736) := by simp only [q11EdgeS005G015082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (872737858320 : Int) * 68719476736 = (54546116145 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G015082E0LogArgument / pow2z q11EdgeS005G015082E0LogK)) = q11EdgeS005G015082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082E0LogUp_exact : rup (q11EdgeS005G015082E0LogArgument / pow2z q11EdgeS005G015082E0LogK) = q11EdgeS005G015082E0LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G015082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G015082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G015082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E0LogArgument = N3.frac (242153980511934776200008165464425841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (152537852429968186100652546025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (305075704859936372201305092050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (242153980511934776200008165464425841 : Int) * 1 * (305075704859936372201305092050000000 : Int) = (242153980511934776200008165464425841 : Int) * 152537852429968186100652546025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E0LogArgument / pow2z q11EdgeS005G015082E0LogK) = N3.frac (242153980511934776200008165464425841) (305075704859936372201305092050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (305075704859936372201305092050000000 : Nat) := by decide +kernel
  have hInt17 : ((872737858321 : Int)-1) * 305075704859936372201305092050000000 < (242153980511934776200008165464425841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (242153980511934776200008165464425841 : Int) * 1099511627776 ≤ (872737858321 : Int) * 305075704859936372201305092050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G015082E0LogArgument / pow2z q11EdgeS005G015082E0LogK)) = N3.frac (872737858321) 1099511627776 := root129_rup_cert (872737858321 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G015082E0LogUp = N3.frac (872737858321) (1099511627776) := by simp only [q11EdgeS005G015082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (872737858321 : Int) * 1099511627776 = (872737858321 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G015082E0LogArgument / pow2z q11EdgeS005G015082E0LogK)) = q11EdgeS005G015082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G015082E0LogY_exact : logCoordinate q11EdgeS005G015082E0LogDown = q11EdgeS005G015082E0LogY := by
  have hBridge1 : q11EdgeS005G015082E0LogDown = N3.frac (54546116145) (68719476736) := by simp only [q11EdgeS005G015082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((54546116145 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-14173360591 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G015082E0LogDown - (1 : Rat)) = N3.frac (-14173360591) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((54546116145 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (123265592881 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G015082E0LogDown + (1 : Rat)) = N3.frac (123265592881) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-14173360591 : Int) * 68719476736 * (123265592881 : Int) = (-14173360591 : Int) * 68719476736 * (123265592881 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G015082E0LogDown - (1 : Rat)) / (q11EdgeS005G015082E0LogDown + (1 : Rat))) = N3.frac (-14173360591) (123265592881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G015082E0LogDown = ((q11EdgeS005G015082E0LogDown - (1 : Rat)) / (q11EdgeS005G015082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G015082E0LogDown = N3.frac (-14173360591) (123265592881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-14173360591 : Int) * 123265592881 = (-14173360591 : Int) * 123265592881 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G015082E0LogDown = q11EdgeS005G015082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G015082E0LogH0 : Rat := ((2818687361097871846230038583831618866160477878212791590813506369102696753002957734621657843415510213372292400590828 : Rat) / 2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465)
def q11EdgeS005G015082E0LogH1 : Rat := ((62055605944861567884129082102496473531539514986261928917913969074874763522334476139618509923 : Rat) / 184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065)
def q11EdgeS005G015082E0LogH2 : Rat := ((2454192931734793720257144330436866575735637727943601042711762439205728 : Rat) / 12154985705160776095978190288516132338972263185649196933133300815018665)
def q11EdgeS005G015082E0LogH3 : Rat := ((23093699180888408663168429559643832167216031279 : Rat) / 159992899946612071614355751858750355914388443253)
def q11EdgeS005G015082E0LogH4 : Rat := ((168946427625331423505300 : Rat) / 1504246232442139350135939)
def q11EdgeS005G015082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082E0LogP1 : Rat := ((200884150442511869281 : Rat) / 15194406388304437880161)
def q11EdgeS005G015082E0LogP2 : Rat := ((40354441899009741646666346754564831456961 : Rat) / 230869985492946712286227636159812923397385921)
def q11EdgeS005G015082E0LogP3 : Rat := ((8106567777464277310932477600291214911602683355872522809515041 : Rat) / 3507932382441782423081728798994554787582182737561095795998066613281)
def q11EdgeS005G015082E0LogP4 : Rat := ((1628480980980552963629795449191027180062156844159403840327737140683960685995355521 : Rat) / 53300950201513425385637841287403822794071707190295134862189395979844252346029736209018241)
def q11EdgeS005G015082E0LogP5 : Rat := ((327136018376066711611013473729452873782871821507427503848558797447724874836463415798411999681873650401 : Rat) / 809876298244572306237212752110244217334264539224880811330211810231403575674995009959426908195067045701021016801)
def q11EdgeS005G015082E0LogP6 : Rat := ((65716441130622112706010418896036789721826868065527260252912586703925955911809528533245751210019099718809130521405605231681 : Rat) / 12305589599783679659648813082413899184769408974977657634886009255042337722524160506645810860224517279837210245873857471336205205584961)
theorem q11EdgeS005G015082E0LogH6_exact : hsum (q11EdgeS005G015082E0LogY ^ 2) 6 0 = q11EdgeS005G015082E0LogH6 := by
  have hBridge1 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge8 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G015082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G015082E0LogH5_exact : hsum (q11EdgeS005G015082E0LogY ^ 2) 5 1 = q11EdgeS005G015082E0LogH5 := by
  have hBridge1 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge8 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200884150442511869281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15194406388304437880161 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH6)) = q11EdgeS005G015082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082E0LogY ^ 2) 5 0 q11EdgeS005G015082E0LogH6 q11EdgeS005G015082E0LogH5 q11EdgeS005G015082E0LogH6_exact hBridge32
theorem q11EdgeS005G015082E0LogH4_exact : hsum (q11EdgeS005G015082E0LogY ^ 2) 4 2 = q11EdgeS005G015082E0LogH4 := by
  have hBridge1 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge8 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E0LogH4 = N3.frac (168946427625331423505300) (1504246232442139350135939) := by simp only [q11EdgeS005G015082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (167138470271348816681771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200884150442511869281 : Int) * (1 : Int) * (167138470271348816681771 : Int) = (200884150442511869281 : Int) * 15194406388304437880161 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH5) = N3.frac (200884150442511869281) (167138470271348816681771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (167138470271348816681771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1504246232442139350135939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 167138470271348816681771 + (200884150442511869281 : Int) * 9) * (1504246232442139350135939 : Int) = (168946427625331423505300 : Int) * 9 * 167138470271348816681771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH5)) = N3.frac (168946427625331423505300) (1504246232442139350135939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1504246232442139350135939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1504246232442139350135939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (168946427625331423505300 : Int) * 1504246232442139350135939 = (168946427625331423505300 : Int) * 1504246232442139350135939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH5)) = q11EdgeS005G015082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082E0LogY ^ 2) 4 1 q11EdgeS005G015082E0LogH5 q11EdgeS005G015082E0LogH4 q11EdgeS005G015082E0LogH5_exact hBridge32
theorem q11EdgeS005G015082E0LogH3_exact : hsum (q11EdgeS005G015082E0LogY ^ 2) 3 3 = q11EdgeS005G015082E0LogH3 := by
  have hBridge1 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge8 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E0LogH3 = N3.frac (23093699180888408663168429559643832167216031279) (159992899946612071614355751858750355914388443253) := by simp only [q11EdgeS005G015082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082E0LogH4 = N3.frac (168946427625331423505300) (1504246232442139350135939) := by simp only [q11EdgeS005G015082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1504246232442139350135939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22856128563801724516336535979821479416341206179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200884150442511869281 : Int) * (168946427625331423505300 : Int) * (22856128563801724516336535979821479416341206179 : Int) = (33938659583812020975984797117478964410689300 : Int) * 15194406388304437880161 * 1504246232442139350135939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH4) = N3.frac (33938659583812020975984797117478964410689300) (22856128563801724516336535979821479416341206179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22856128563801724516336535979821479416341206179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (159992899946612071614355751858750355914388443253 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22856128563801724516336535979821479416341206179 + (33938659583812020975984797117478964410689300 : Int) * 7) * (159992899946612071614355751858750355914388443253 : Int) = (23093699180888408663168429559643832167216031279 : Int) * 7 * 22856128563801724516336535979821479416341206179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH4)) = N3.frac (23093699180888408663168429559643832167216031279) (159992899946612071614355751858750355914388443253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159992899946612071614355751858750355914388443253 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (159992899946612071614355751858750355914388443253 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23093699180888408663168429559643832167216031279 : Int) * 159992899946612071614355751858750355914388443253 = (23093699180888408663168429559643832167216031279 : Int) * 159992899946612071614355751858750355914388443253 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH4)) = q11EdgeS005G015082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082E0LogY ^ 2) 3 2 q11EdgeS005G015082E0LogH4 q11EdgeS005G015082E0LogH3 q11EdgeS005G015082E0LogH4_exact hBridge32
theorem q11EdgeS005G015082E0LogH2_exact : hsum (q11EdgeS005G015082E0LogY ^ 2) 2 4 = q11EdgeS005G015082E0LogH2 := by
  have hBridge1 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge8 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E0LogH2 = N3.frac (2454192931734793720257144330436866575735637727943601042711762439205728) (12154985705160776095978190288516132338972263185649196933133300815018665) := by simp only [q11EdgeS005G015082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082E0LogH3 = N3.frac (23093699180888408663168429559643832167216031279) (159992899946612071614355751858750355914388443253) := by simp only [q11EdgeS005G015082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (159992899946612071614355751858750355914388443253 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2430997141032155219195638057703226467794452637129839386626660163003733 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200884150442511869281 : Int) * (23093699180888408663168429559643832167216031279 : Int) * (2430997141032155219195638057703226467794452637129839386626660163003733 : Int) = (4639158140527700212301254546728021588237018162752331217020455240399 : Int) * 15194406388304437880161 * 159992899946612071614355751858750355914388443253 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH3) = N3.frac (4639158140527700212301254546728021588237018162752331217020455240399) (2430997141032155219195638057703226467794452637129839386626660163003733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2430997141032155219195638057703226467794452637129839386626660163003733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12154985705160776095978190288516132338972263185649196933133300815018665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2430997141032155219195638057703226467794452637129839386626660163003733 + (4639158140527700212301254546728021588237018162752331217020455240399 : Int) * 5) * (12154985705160776095978190288516132338972263185649196933133300815018665 : Int) = (2454192931734793720257144330436866575735637727943601042711762439205728 : Int) * 5 * 2430997141032155219195638057703226467794452637129839386626660163003733 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH3)) = N3.frac (2454192931734793720257144330436866575735637727943601042711762439205728) (12154985705160776095978190288516132338972263185649196933133300815018665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12154985705160776095978190288516132338972263185649196933133300815018665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12154985705160776095978190288516132338972263185649196933133300815018665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2454192931734793720257144330436866575735637727943601042711762439205728 : Int) * 12154985705160776095978190288516132338972263185649196933133300815018665 = (2454192931734793720257144330436866575735637727943601042711762439205728 : Int) * 12154985705160776095978190288516132338972263185649196933133300815018665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH3)) = q11EdgeS005G015082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082E0LogY ^ 2) 2 3 q11EdgeS005G015082E0LogH3 q11EdgeS005G015082E0LogH2 q11EdgeS005G015082E0LogH3_exact hBridge32
theorem q11EdgeS005G015082E0LogH1_exact : hsum (q11EdgeS005G015082E0LogY ^ 2) 1 5 = q11EdgeS005G015082E0LogH1 := by
  have hBridge1 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge8 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E0LogH1 = N3.frac (62055605944861567884129082102496473531539514986261928917913969074874763522334476139618509923) (184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065) := by simp only [q11EdgeS005G015082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082E0LogH2 = N3.frac (2454192931734793720257144330436866575735637727943601042711762439205728) (12154985705160776095978190288516132338972263185649196933133300815018665) := by simp only [q11EdgeS005G015082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12154985705160776095978190288516132338972263185649196933133300815018665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200884150442511869281 : Int) * (2454192931734793720257144330436866575735637727943601042711762439205728 : Int) * (184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 : Int) = (493008462113561563717375415545058204386693181471048152085216718154652062670130818202441568 : Int) * 15194406388304437880161 * 12154985705160776095978190288516132338972263185649196933133300815018665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH2) = N3.frac (493008462113561563717375415545058204386693181471048152085216718154652062670130818202441568) (184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 + (493008462113561563717375415545058204386693181471048152085216718154652062670130818202441568 : Int) * 3) * (184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 : Int) = (62055605944861567884129082102496473531539514986261928917913969074874763522334476139618509923 : Int) * 3 * 184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH2)) = N3.frac (62055605944861567884129082102496473531539514986261928917913969074874763522334476139618509923) (184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62055605944861567884129082102496473531539514986261928917913969074874763522334476139618509923 : Int) * 184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 = (62055605944861567884129082102496473531539514986261928917913969074874763522334476139618509923 : Int) * 184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH2)) = q11EdgeS005G015082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082E0LogY ^ 2) 1 4 q11EdgeS005G015082E0LogH2 q11EdgeS005G015082E0LogH1 q11EdgeS005G015082E0LogH2_exact hBridge32
theorem q11EdgeS005G015082E0LogH0_exact : hsum (q11EdgeS005G015082E0LogY ^ 2) 0 6 = q11EdgeS005G015082E0LogH0 := by
  have hBridge1 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge8 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G015082E0LogH0 = N3.frac (2818687361097871846230038583831618866160477878212791590813506369102696753002957734621657843415510213372292400590828) (2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465) := by simp only [q11EdgeS005G015082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G015082E0LogH1 = N3.frac (62055605944861567884129082102496473531539514986261928917913969074874763522334476139618509923) (184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065) := by simp only [q11EdgeS005G015082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (200884150442511869281 : Int) * (62055605944861567884129082102496473531539514986261928917913969074874763522334476139618509923 : Int) * (2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 : Int) = (12465987680428805118096397769622653097251249798579579554322446650883363289100025112243606519602900018254577375363 : Int) * 15194406388304437880161 * 184687792448244018961235120060854245981458465414372642297486257070160334378993035964248205065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH1) = N3.frac (12465987680428805118096397769622653097251249798579579554322446650883363289100025112243606519602900018254577375363) (2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 + (12465987680428805118096397769622653097251249798579579554322446650883363289100025112243606519602900018254577375363 : Int) * 1) * (2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 : Int) = (2818687361097871846230038583831618866160477878212791590813506369102696753002957734621657843415510213372292400590828 : Int) * 1 * 2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH1)) = N3.frac (2818687361097871846230038583831618866160477878212791590813506369102696753002957734621657843415510213372292400590828) (2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2818687361097871846230038583831618866160477878212791590813506369102696753002957734621657843415510213372292400590828 : Int) * 2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 = (2818687361097871846230038583831618866160477878212791590813506369102696753002957734621657843415510213372292400590828 : Int) * 2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G015082E0LogY ^ 2) * q11EdgeS005G015082E0LogH1)) = q11EdgeS005G015082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G015082E0LogY ^ 2) 0 5 q11EdgeS005G015082E0LogH1 q11EdgeS005G015082E0LogH0 q11EdgeS005G015082E0LogH1_exact hBridge32
theorem q11EdgeS005G015082E0LogP0_exact : (q11EdgeS005G015082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G015082E0LogP0 := by
  have hBridge1 : q11EdgeS005G015082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G015082E0LogP1_exact : (q11EdgeS005G015082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G015082E0LogP1 := by
  have hBridge1 : q11EdgeS005G015082E0LogP1 = N3.frac (200884150442511869281) (15194406388304437880161) := by simp only [q11EdgeS005G015082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge10 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (200884150442511869281 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 1 * 15194406388304437880161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E0LogP0 * (q11EdgeS005G015082E0LogY ^ 2)) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (200884150442511869281 : Int) * 15194406388304437880161 = (200884150442511869281 : Int) * 15194406388304437880161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082E0LogP0 * (q11EdgeS005G015082E0LogY ^ 2)) = q11EdgeS005G015082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E0LogY ^ 2) 0 q11EdgeS005G015082E0LogP0 q11EdgeS005G015082E0LogP1 q11EdgeS005G015082E0LogP0_exact hBridge19
theorem q11EdgeS005G015082E0LogP2_exact : (q11EdgeS005G015082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G015082E0LogP2 := by
  have hBridge1 : q11EdgeS005G015082E0LogP2 = N3.frac (40354441899009741646666346754564831456961) (230869985492946712286227636159812923397385921) := by simp only [q11EdgeS005G015082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E0LogP1 = N3.frac (200884150442511869281) (15194406388304437880161) := by simp only [q11EdgeS005G015082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge10 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge9.trans hBridge8
  have hInt11 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (230869985492946712286227636159812923397385921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (200884150442511869281 : Int) * (200884150442511869281 : Int) * (230869985492946712286227636159812923397385921 : Int) = (40354441899009741646666346754564831456961 : Int) * 15194406388304437880161 * 15194406388304437880161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E0LogP1 * (q11EdgeS005G015082E0LogY ^ 2)) = N3.frac (40354441899009741646666346754564831456961) (230869985492946712286227636159812923397385921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230869985492946712286227636159812923397385921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (230869985492946712286227636159812923397385921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40354441899009741646666346754564831456961 : Int) * 230869985492946712286227636159812923397385921 = (40354441899009741646666346754564831456961 : Int) * 230869985492946712286227636159812923397385921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082E0LogP1 * (q11EdgeS005G015082E0LogY ^ 2)) = q11EdgeS005G015082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E0LogY ^ 2) 1 q11EdgeS005G015082E0LogP1 q11EdgeS005G015082E0LogP2 q11EdgeS005G015082E0LogP1_exact hBridge19
theorem q11EdgeS005G015082E0LogP3_exact : (q11EdgeS005G015082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G015082E0LogP3 := by
  have hBridge1 : q11EdgeS005G015082E0LogP3 = N3.frac (8106567777464277310932477600291214911602683355872522809515041) (3507932382441782423081728798994554787582182737561095795998066613281) := by simp only [q11EdgeS005G015082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E0LogP2 = N3.frac (40354441899009741646666346754564831456961) (230869985492946712286227636159812923397385921) := by simp only [q11EdgeS005G015082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge10 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge9.trans hBridge8
  have hInt11 : (230869985492946712286227636159812923397385921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3507932382441782423081728798994554787582182737561095795998066613281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40354441899009741646666346754564831456961 : Int) * (200884150442511869281 : Int) * (3507932382441782423081728798994554787582182737561095795998066613281 : Int) = (8106567777464277310932477600291214911602683355872522809515041 : Int) * 230869985492946712286227636159812923397385921 * 15194406388304437880161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E0LogP2 * (q11EdgeS005G015082E0LogY ^ 2)) = N3.frac (8106567777464277310932477600291214911602683355872522809515041) (3507932382441782423081728798994554787582182737561095795998066613281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3507932382441782423081728798994554787582182737561095795998066613281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3507932382441782423081728798994554787582182737561095795998066613281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8106567777464277310932477600291214911602683355872522809515041 : Int) * 3507932382441782423081728798994554787582182737561095795998066613281 = (8106567777464277310932477600291214911602683355872522809515041 : Int) * 3507932382441782423081728798994554787582182737561095795998066613281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082E0LogP2 * (q11EdgeS005G015082E0LogY ^ 2)) = q11EdgeS005G015082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E0LogY ^ 2) 2 q11EdgeS005G015082E0LogP2 q11EdgeS005G015082E0LogP3 q11EdgeS005G015082E0LogP2_exact hBridge19
theorem q11EdgeS005G015082E0LogP4_exact : (q11EdgeS005G015082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G015082E0LogP4 := by
  have hBridge1 : q11EdgeS005G015082E0LogP4 = N3.frac (1628480980980552963629795449191027180062156844159403840327737140683960685995355521) (53300950201513425385637841287403822794071707190295134862189395979844252346029736209018241) := by simp only [q11EdgeS005G015082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E0LogP3 = N3.frac (8106567777464277310932477600291214911602683355872522809515041) (3507932382441782423081728798994554787582182737561095795998066613281) := by simp only [q11EdgeS005G015082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge10 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge9.trans hBridge8
  have hInt11 : (3507932382441782423081728798994554787582182737561095795998066613281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (53300950201513425385637841287403822794071707190295134862189395979844252346029736209018241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8106567777464277310932477600291214911602683355872522809515041 : Int) * (200884150442511869281 : Int) * (53300950201513425385637841287403822794071707190295134862189395979844252346029736209018241 : Int) = (1628480980980552963629795449191027180062156844159403840327737140683960685995355521 : Int) * 3507932382441782423081728798994554787582182737561095795998066613281 * 15194406388304437880161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E0LogP3 * (q11EdgeS005G015082E0LogY ^ 2)) = N3.frac (1628480980980552963629795449191027180062156844159403840327737140683960685995355521) (53300950201513425385637841287403822794071707190295134862189395979844252346029736209018241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53300950201513425385637841287403822794071707190295134862189395979844252346029736209018241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (53300950201513425385637841287403822794071707190295134862189395979844252346029736209018241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1628480980980552963629795449191027180062156844159403840327737140683960685995355521 : Int) * 53300950201513425385637841287403822794071707190295134862189395979844252346029736209018241 = (1628480980980552963629795449191027180062156844159403840327737140683960685995355521 : Int) * 53300950201513425385637841287403822794071707190295134862189395979844252346029736209018241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082E0LogP3 * (q11EdgeS005G015082E0LogY ^ 2)) = q11EdgeS005G015082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E0LogY ^ 2) 3 q11EdgeS005G015082E0LogP3 q11EdgeS005G015082E0LogP4 q11EdgeS005G015082E0LogP3_exact hBridge19
theorem q11EdgeS005G015082E0LogP5_exact : (q11EdgeS005G015082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G015082E0LogP5 := by
  have hBridge1 : q11EdgeS005G015082E0LogP5 = N3.frac (327136018376066711611013473729452873782871821507427503848558797447724874836463415798411999681873650401) (809876298244572306237212752110244217334264539224880811330211810231403575674995009959426908195067045701021016801) := by simp only [q11EdgeS005G015082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E0LogP4 = N3.frac (1628480980980552963629795449191027180062156844159403840327737140683960685995355521) (53300950201513425385637841287403822794071707190295134862189395979844252346029736209018241) := by simp only [q11EdgeS005G015082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge10 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge9.trans hBridge8
  have hInt11 : (53300950201513425385637841287403822794071707190295134862189395979844252346029736209018241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (809876298244572306237212752110244217334264539224880811330211810231403575674995009959426908195067045701021016801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1628480980980552963629795449191027180062156844159403840327737140683960685995355521 : Int) * (200884150442511869281 : Int) * (809876298244572306237212752110244217334264539224880811330211810231403575674995009959426908195067045701021016801 : Int) = (327136018376066711611013473729452873782871821507427503848558797447724874836463415798411999681873650401 : Int) * 53300950201513425385637841287403822794071707190295134862189395979844252346029736209018241 * 15194406388304437880161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E0LogP4 * (q11EdgeS005G015082E0LogY ^ 2)) = N3.frac (327136018376066711611013473729452873782871821507427503848558797447724874836463415798411999681873650401) (809876298244572306237212752110244217334264539224880811330211810231403575674995009959426908195067045701021016801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (809876298244572306237212752110244217334264539224880811330211810231403575674995009959426908195067045701021016801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (809876298244572306237212752110244217334264539224880811330211810231403575674995009959426908195067045701021016801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (327136018376066711611013473729452873782871821507427503848558797447724874836463415798411999681873650401 : Int) * 809876298244572306237212752110244217334264539224880811330211810231403575674995009959426908195067045701021016801 = (327136018376066711611013473729452873782871821507427503848558797447724874836463415798411999681873650401 : Int) * 809876298244572306237212752110244217334264539224880811330211810231403575674995009959426908195067045701021016801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082E0LogP4 * (q11EdgeS005G015082E0LogY ^ 2)) = q11EdgeS005G015082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E0LogY ^ 2) 4 q11EdgeS005G015082E0LogP4 q11EdgeS005G015082E0LogP5 q11EdgeS005G015082E0LogP4_exact hBridge19
theorem q11EdgeS005G015082E0LogP6_exact : (q11EdgeS005G015082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G015082E0LogP6 := by
  have hBridge1 : q11EdgeS005G015082E0LogP6 = N3.frac (65716441130622112706010418896036789721826868065527260252912586703925955911809528533245751210019099718809130521405605231681) (12305589599783679659648813082413899184769408974977657634886009255042337722524160506645810860224517279837210245873857471336205205584961) := by simp only [q11EdgeS005G015082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G015082E0LogP5 = N3.frac (327136018376066711611013473729452873782871821507427503848558797447724874836463415798411999681873650401) (809876298244572306237212752110244217334264539224880811330211810231403575674995009959426908195067045701021016801) := by simp only [q11EdgeS005G015082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge10 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge9.trans hBridge8
  have hInt11 : (809876298244572306237212752110244217334264539224880811330211810231403575674995009959426908195067045701021016801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12305589599783679659648813082413899184769408974977657634886009255042337722524160506645810860224517279837210245873857471336205205584961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (327136018376066711611013473729452873782871821507427503848558797447724874836463415798411999681873650401 : Int) * (200884150442511869281 : Int) * (12305589599783679659648813082413899184769408974977657634886009255042337722524160506645810860224517279837210245873857471336205205584961 : Int) = (65716441130622112706010418896036789721826868065527260252912586703925955911809528533245751210019099718809130521405605231681 : Int) * 809876298244572306237212752110244217334264539224880811330211810231403575674995009959426908195067045701021016801 * 15194406388304437880161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G015082E0LogP5 * (q11EdgeS005G015082E0LogY ^ 2)) = N3.frac (65716441130622112706010418896036789721826868065527260252912586703925955911809528533245751210019099718809130521405605231681) (12305589599783679659648813082413899184769408974977657634886009255042337722524160506645810860224517279837210245873857471336205205584961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12305589599783679659648813082413899184769408974977657634886009255042337722524160506645810860224517279837210245873857471336205205584961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12305589599783679659648813082413899184769408974977657634886009255042337722524160506645810860224517279837210245873857471336205205584961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (65716441130622112706010418896036789721826868065527260252912586703925955911809528533245751210019099718809130521405605231681 : Int) * 12305589599783679659648813082413899184769408974977657634886009255042337722524160506645810860224517279837210245873857471336205205584961 = (65716441130622112706010418896036789721826868065527260252912586703925955911809528533245751210019099718809130521405605231681 : Int) * 12305589599783679659648813082413899184769408974977657634886009255042337722524160506645810860224517279837210245873857471336205205584961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G015082E0LogP5 * (q11EdgeS005G015082E0LogY ^ 2)) = q11EdgeS005G015082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E0LogY ^ 2) 5 q11EdgeS005G015082E0LogP5 q11EdgeS005G015082E0LogP6 q11EdgeS005G015082E0LogP5_exact hBridge19
def q11EdgeS005G015082E0LogPositive : QI := ⟨((127037856327 : Rat) / 274877906944), ((508151425313 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082E0LogPositive_exact : logPos q11EdgeS005G015082E0LogArgument q11EdgeS005G015082E0LogK = q11EdgeS005G015082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G015082E0LogArgument q11EdgeS005G015082E0LogK q11EdgeS005G015082E0LogDown q11EdgeS005G015082E0LogUp q11EdgeS005G015082E0LogY q11EdgeS005G015082E0LogH0 q11EdgeS005G015082E0LogP6 q11EdgeS005G015082E0LogPositive
    q11EdgeS005G015082E0LogDown_exact q11EdgeS005G015082E0LogUp_exact q11EdgeS005G015082E0LogY_exact q11EdgeS005G015082E0LogH0_exact q11EdgeS005G015082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082E0LogDown = N3.frac (54546116145) (68719476736) := by simp only [q11EdgeS005G015082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082E0LogUp = N3.frac (872737858321) (1099511627776) := by simp only [q11EdgeS005G015082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082E0LogY = N3.frac (-14173360591) (123265592881) := by simp only [q11EdgeS005G015082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G015082E0LogH0 = N3.frac (2818687361097871846230038583831618866160477878212791590813506369102696753002957734621657843415510213372292400590828) (2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465) := by simp only [q11EdgeS005G015082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082E0LogP6 = N3.frac (65716441130622112706010418896036789721826868065527260252912586703925955911809528533245751210019099718809130521405605231681) (12305589599783679659648813082413899184769408974977657634886009255042337722524160506645810860224517279837210245873857471336205205584961) := by simp only [q11EdgeS005G015082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (54546116145 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G015082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (123265592881 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-14173360591 : Int) * 1 < (0 : Int) * 123265592881 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G015082E0LogY) = N3.frac (14173360591) (123265592881) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14173360591) (123265592881))
  have hInt18 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-14173360591 : Int) * (2818687361097871846230038583831618866160477878212791590813506369102696753002957734621657843415510213372292400590828 : Int) * (345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665 : Int) = (-39950272362134363319325240784488516617371020640788477845332348802367662190835782062325241572951441296368850321862826691259348 : Int) * 123265592881 * 2806221373417443041111942186061996213063226628414212011259183922451813389713857709509414236895907313354037823215465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogH0) = N3.frac (-39950272362134363319325240784488516617371020640788477845332348802367662190835782062325241572951441296368850321862826691259348) (345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-39950272362134363319325240784488516617371020640788477845332348802367662190835782062325241572951441296368850321862826691259348 : Int) * (345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665 : Int) = (-79900544724268726638650481568977033234742041281576955690664697604735324381671564124650483145902882592737700643725653382518696 : Int) * 1 * 345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogH0)) = N3.frac (-79900544724268726638650481568977033234742041281576955690664697604735324381671564124650483145902882592737700643725653382518696) (345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (12305589599783679659648813082413899184769408974977657634886009255042337722524160506645810860224517279837210245873857471336205205584961 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1516855797767602782594391236851698397645563762572583462092860159674846898123171912698501216360563743271163108122688825142748797947108710082262641 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14173360591 : Int) * (65716441130622112706010418896036789721826868065527260252912586703925955911809528533245751210019099718809130521405605231681 : Int) * (1516855797767602782594391236851698397645563762572583462092860159674846898123171912698501216360563743271163108122688825142748797947108710082262641 : Int) = (931422816901530935540528440016489561529494784364900476104831949357294728502444643211395363518275272311868511983065487117210910083471 : Int) * 123265592881 * 12305589599783679659648813082413899184769408974977657634886009255042337722524160506645810860224517279837210245873857471336205205584961 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G015082E0LogY) * q11EdgeS005G015082E0LogP6) = N3.frac (931422816901530935540528440016489561529494784364900476104831949357294728502444643211395363518275272311868511983065487117210910083471) (1516855797767602782594391236851698397645563762572583462092860159674846898123171912698501216360563743271163108122688825142748797947108710082262641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (123265592881 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-14173360591 : Int) * (-14173360591 : Int) * (15194406388304437880161 : Int) = (200884150442511869281 : Int) * 123265592881 * 123265592881 := by decide +kernel
  have hBridge37 : (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) = N3.frac (200884150442511869281) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G015082E0LogY ^ 2) = (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogY) := pow_two q11EdgeS005G015082E0LogY
  have hBridge39 : (q11EdgeS005G015082E0LogY ^ 2) = N3.frac (200884150442511869281) (15194406388304437880161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 15194406388304437880161 - (200884150442511869281 : Int) * 1) * (15194406388304437880161 : Int) = (14993522237861926010880 : Int) * 1 * 15194406388304437880161 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G015082E0LogY ^ 2)) = N3.frac (14993522237861926010880) (15194406388304437880161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1516855797767602782594391236851698397645563762572583462092860159674846898123171912698501216360563743271163108122688825142748797947108710082262641 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (15194406388304437880161 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1496801556720523174472857896721174239890184185752479892437130255058662386444140685646877040518231473995470969804190859513900306999974479297249280 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (14993522237861926010880 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (931422816901530935540528440016489561529494784364900476104831949357294728502444643211395363518275272311868511983065487117210910083471 : Int) * 15194406388304437880161 * (1496801556720523174472857896721174239890184185752479892437130255058662386444140685646877040518231473995470969804190859513900306999974479297249280 : Int) = (931422816901530935540528440016489561529494784364900476104831949357294728502444643211395363518275272311868511983065487117210910083471 : Int) * 1516855797767602782594391236851698397645563762572583462092860159674846898123171912698501216360563743271163108122688825142748797947108710082262641 * (14993522237861926010880 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G015082E0LogY) * q11EdgeS005G015082E0LogP6) / ((1 : Rat) - (q11EdgeS005G015082E0LogY ^ 2))) = N3.frac (931422816901530935540528440016489561529494784364900476104831949357294728502444643211395363518275272311868511983065487117210910083471) (1496801556720523174472857896721174239890184185752479892437130255058662386444140685646877040518231473995470969804190859513900306999974479297249280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1496801556720523174472857896721174239890184185752479892437130255058662386444140685646877040518231473995470969804190859513900306999974479297249280 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (748400778360261587236428948360587119945092092876239946218565127529331193222070342823438520259115736997735484902095429756950153499987239648624640 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (931422816901530935540528440016489561529494784364900476104831949357294728502444643211395363518275272311868511983065487117210910083471 : Int) * (748400778360261587236428948360587119945092092876239946218565127529331193222070342823438520259115736997735484902095429756950153499987239648624640 : Int) = (931422816901530935540528440016489561529494784364900476104831949357294728502444643211395363518275272311868511983065487117210910083471 : Int) * 1 * 1496801556720523174472857896721174239890184185752479892437130255058662386444140685646877040518231473995470969804190859513900306999974479297249280 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G015082E0LogY) * q11EdgeS005G015082E0LogP6) / ((1 : Rat) - (q11EdgeS005G015082E0LogY ^ 2)))) = N3.frac (931422816901530935540528440016489561529494784364900476104831949357294728502444643211395363518275272311868511983065487117210910083471) (748400778360261587236428948360587119945092092876239946218565127529331193222070342823438520259115736997735484902095429756950153499987239648624640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G015082E0LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G015082E0LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G015082E0LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G015082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((872737858321 : Int) * 68719476736 - (54546116145 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeS005G015082E0LogUp - q11EdgeS005G015082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (872737858320 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (54546116145 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (872737858320 : Int) = (1 : Int) * 1099511627776 * (54546116145 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082E0LogUp - q11EdgeS005G015082E0LogDown) / q11EdgeS005G015082E0LogDown) = N3.frac (1) (872737858320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (748400778360261587236428948360587119945092092876239946218565127529331193222070342823438520259115736997735484902095429756950153499987239648624640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (172880579801220426651615087071295624707316273454411427576488544459275505634298249192214298179855735246476897012384044273855485458497052358832291840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-79900544724268726638650481568977033234742041281576955690664697604735324381671564124650483145902882592737700643725653382518696 : Int) * 748400778360261587236428948360587119945092092876239946218565127529331193222070342823438520259115736997735484902095429756950153499987239648624640 - (931422816901530935540528440016489561529494784364900476104831949357294728502444643211395363518275272311868511983065487117210910083471 : Int) * 345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665) * (172880579801220426651615087071295624707316273454411427576488544459275505634298249192214298179855735246476897012384044273855485458497052358832291840 : Int) = (-39933019804901976810757861384510028668068214913128461756601716846702511536237931118151912471021122182600244051870748176007367996369371399239262217 : Int) * 345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665 * 748400778360261587236428948360587119945092092876239946218565127529331193222070342823438520259115736997735484902095429756950153499987239648624640 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082E0LogY) * q11EdgeS005G015082E0LogP6) / ((1 : Rat) - (q11EdgeS005G015082E0LogY ^ 2))))) = N3.frac (-39933019804901976810757861384510028668068214913128461756601716846702511536237931118151912471021122182600244051870748176007367996369371399239262217) (172880579801220426651615087071295624707316273454411427576488544459275505634298249192214298179855735246476897012384044273855485458497052358832291840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G015082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (172880579801220426651615087071295624707316273454411427576488544459275505634298249192214298179855735246476897012384044273855485458497052358832291840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (16487176876184504189645298678521692724925639481965201146744589277198362887792420310231618707643102192542733861196903636346386476373391376384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-39933019804901976810757861384510028668068214913128461756601716846702511536237931118151912471021122182600244051870748176007367996369371399239262217 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 172880579801220426651615087071295624707316273454411427576488544459275505634298249192214298179855735246476897012384044273855485458497052358832291840) * (16487176876184504189645298678521692724925639481965201146744589277198362887792420310231618707643102192542733861196903636346386476373391376384000000000000000000000 : Int) = (7619730630672702048319884378440127919871178657123775351612600546406411600003718905107018114053804303361190951960012058844770052764578282375198846786671501842503 : Int) * 172880579801220426651615087071295624707316273454411427576488544459275505634298249192214298179855735246476897012384044273855485458497052358832291840 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082E0LogY) * q11EdgeS005G015082E0LogP6) / ((1 : Rat) - (q11EdgeS005G015082E0LogY ^ 2))))) + ((q11EdgeS005G015082E0LogK : Rat) * L2.lo)) = N3.frac (7619730630672702048319884378440127919871178657123775351612600546406411600003718905107018114053804303361190951960012058844770052764578282375198846786671501842503) (16487176876184504189645298678521692724925639481965201146744589277198362887792420310231618707643102192542733861196903636346386476373391376384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (748400778360261587236428948360587119945092092876239946218565127529331193222070342823438520259115736997735484902095429756950153499987239648624640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (34576115960244085330323017414259124941463254690882285515297708891855101126859649838442859635971147049295379402476808854771097091699410471766458368 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-79900544724268726638650481568977033234742041281576955690664697604735324381671564124650483145902882592737700643725653382518696 : Int) * 748400778360261587236428948360587119945092092876239946218565127529331193222070342823438520259115736997735484902095429756950153499987239648624640 + (931422816901530935540528440016489561529494784364900476104831949357294728502444643211395363518275272311868511983065487117210910083471 : Int) * 345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665) * (34576115960244085330323017414259124941463254690882285515297708891855101126859649838442859635971147049295379402476808854771097091699410471766458368 : Int) = (-7986603960894331893869870818458060905756119347140367033245026565348415835126972190716756609171491504930960175212532984694238348264243991756139723 : Int) * 345910541349635209569711211054327177825615427490344524414294753557245904636652977504350617561996200063009320933952959033104665 * 748400778360261587236428948360587119945092092876239946218565127529331193222070342823438520259115736997735484902095429756950153499987239648624640 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082E0LogY) * q11EdgeS005G015082E0LogP6) / ((1 : Rat) - (q11EdgeS005G015082E0LogY ^ 2))))) = N3.frac (-7986603960894331893869870818458060905756119347140367033245026565348415835126972190716756609171491504930960175212532984694238348264243991756139723) (34576115960244085330323017414259124941463254690882285515297708891855101126859649838442859635971147049295379402476808854771097091699410471766458368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (34576115960244085330323017414259124941463254690882285515297708891855101126859649838442859635971147049295379402476808854771097091699410471766458368 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (872737858320 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (172880579801220426651615087071295624707316273454411427576488544459275505634298249192214298179855735246476897012384044273855485458497052358832291840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-7986603960894331893869870818458060905756119347140367033245026565348415835126972190716756609171491504930960175212532984694238348264243991756139723 : Int) * 872737858320 + (1 : Int) * 34576115960244085330323017414259124941463254690882285515297708891855101126859649838442859635971147049295379402476808854771097091699410471766458368) * (172880579801220426651615087071295624707316273454411427576488544459275505634298249192214298179855735246476897012384044273855485458497052358832291840 : Int) = (-39933019804273569541024242235406035744294878214629169212605920948324469906110494177017868472353162911301977285163078500437258923314604983111360503 : Int) * 34576115960244085330323017414259124941463254690882285515297708891855101126859649838442859635971147049295379402476808854771097091699410471766458368 * 872737858320 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082E0LogY) * q11EdgeS005G015082E0LogP6) / ((1 : Rat) - (q11EdgeS005G015082E0LogY ^ 2))))) + ((q11EdgeS005G015082E0LogUp - q11EdgeS005G015082E0LogDown) / q11EdgeS005G015082E0LogDown)) = N3.frac (-39933019804273569541024242235406035744294878214629169212605920948324469906110494177017868472353162911301977285163078500437258923314604983111360503) (172880579801220426651615087071295624707316273454411427576488544459275505634298249192214298179855735246476897012384044273855485458497052358832291840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G015082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (172880579801220426651615087071295624707316273454411427576488544459275505634298249192214298179855735246476897012384044273855485458497052358832291840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (16487176876184504189645298678521692724925639481965201146744589277198362887792420310231618707643102192542733861196903636346386476373391376384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-39933019804273569541024242235406035744294878214629169212605920948324469906110494177017868472353162911301977285163078500437258923314604983111360503 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 172880579801220426651615087071295624707316273454411427576488544459275505634298249192214298179855735246476897012384044273855485458497052358832291840) * (16487176876184504189645298678521692724925639481965201146744589277198362887792420310231618707643102192542733861196903636346386476373391376384000000000000000000000 : Int) = (7619730630732631635675164275071865948438011369828489952051969001514334445625202277375057770149524358034431715136694093415138435224900706348449922479658662750137 : Int) * 172880579801220426651615087071295624707316273454411427576488544459275505634298249192214298179855735246476897012384044273855485458497052358832291840 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082E0LogY) * q11EdgeS005G015082E0LogP6) / ((1 : Rat) - (q11EdgeS005G015082E0LogY ^ 2))))) + ((q11EdgeS005G015082E0LogUp - q11EdgeS005G015082E0LogDown) / q11EdgeS005G015082E0LogDown)) + ((q11EdgeS005G015082E0LogK : Rat) * L2.hi)) = N3.frac (7619730630732631635675164275071865948438011369828489952051969001514334445625202277375057770149524358034431715136694093415138435224900706348449922479658662750137) (16487176876184504189645298678521692724925639481965201146744589277198362887792420310231618707643102192542733861196903636346386476373391376384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16487176876184504189645298678521692724925639481965201146744589277198362887792420310231618707643102192542733861196903636346386476373391376384000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (508151425308 : Int) * 16487176876184504189645298678521692724925639481965201146744589277198362887792420310231618707643102192542733861196903636346386476373391376384000000000000000000000 ≤ (7619730630672702048319884378440127919871178657123775351612600546406411600003718905107018114053804303361190951960012058844770052764578282375198846786671501842503 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (7619730630672702048319884378440127919871178657123775351612600546406411600003718905107018114053804303361190951960012058844770052764578282375198846786671501842503 : Int) * 1099511627776 < ((508151425308 : Int)+1) * 16487176876184504189645298678521692724925639481965201146744589277198362887792420310231618707643102192542733861196903636346386476373391376384000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082E0LogY) * q11EdgeS005G015082E0LogP6) / ((1 : Rat) - (q11EdgeS005G015082E0LogY ^ 2))))) + ((q11EdgeS005G015082E0LogK : Rat) * L2.lo))) = N3.frac (508151425308) 1099511627776 := root129_rdn_cert (508151425308 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16487176876184504189645298678521692724925639481965201146744589277198362887792420310231618707643102192542733861196903636346386476373391376384000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((508151425313 : Int)-1) * 16487176876184504189645298678521692724925639481965201146744589277198362887792420310231618707643102192542733861196903636346386476373391376384000000000000000000000 < (7619730630732631635675164275071865948438011369828489952051969001514334445625202277375057770149524358034431715136694093415138435224900706348449922479658662750137 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (7619730630732631635675164275071865948438011369828489952051969001514334445625202277375057770149524358034431715136694093415138435224900706348449922479658662750137 : Int) * 1099511627776 ≤ (508151425313 : Int) * 16487176876184504189645298678521692724925639481965201146744589277198362887792420310231618707643102192542733861196903636346386476373391376384000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082E0LogY) * q11EdgeS005G015082E0LogP6) / ((1 : Rat) - (q11EdgeS005G015082E0LogY ^ 2))))) + ((q11EdgeS005G015082E0LogUp - q11EdgeS005G015082E0LogDown) / q11EdgeS005G015082E0LogDown)) + ((q11EdgeS005G015082E0LogK : Rat) * L2.hi))) = N3.frac (508151425313) 1099511627776 := root129_rup_cert (508151425313 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G015082E0LogPositive.lo = N3.frac (127037856327) (274877906944) := by simp only [q11EdgeS005G015082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G015082E0LogPositive.hi = N3.frac (508151425313) (1099511627776) := by simp only [q11EdgeS005G015082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (508151425308 : Int) * 274877906944 = (127037856327 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G015082E0LogY) * q11EdgeS005G015082E0LogP6) / ((1 : Rat) - (q11EdgeS005G015082E0LogY ^ 2))))) + ((q11EdgeS005G015082E0LogK : Rat) * L2.lo))) = q11EdgeS005G015082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (508151425313 : Int) * 1099511627776 = (508151425313 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G015082E0LogY * q11EdgeS005G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G015082E0LogY) * q11EdgeS005G015082E0LogP6) / ((1 : Rat) - (q11EdgeS005G015082E0LogY ^ 2))))) + ((q11EdgeS005G015082E0LogUp - q11EdgeS005G015082E0LogDown) / q11EdgeS005G015082E0LogDown)) + ((q11EdgeS005G015082E0LogK : Rat) * L2.hi))) = q11EdgeS005G015082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G015082E0LogValue : QI := ⟨((127037856327 : Rat) / 274877906944), ((508151425313 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G015082E0LogValue_exact : logI q11EdgeS005G015082E0LogArgument = q11EdgeS005G015082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G015082E0LogArgument q11EdgeS005G015082E0LogK q11EdgeS005G015082E0LogPositive q11EdgeS005G015082E0LogValue q11EdgeS005G015082E0LogK_exact q11EdgeS005G015082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082E0LogArgument = N3.frac (242153980511934776200008165464425841) (152537852429968186100652546025000000) := by simp only [q11EdgeS005G015082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (152537852429968186100652546025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 152537852429968186100652546025000000 < (242153980511934776200008165464425841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G015082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082E0LogPositive.lo = N3.frac (127037856327) (274877906944) := by simp only [q11EdgeS005G015082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G015082E0LogPositive.hi = N3.frac (508151425313) (1099511627776) := by simp only [q11EdgeS005G015082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G015082E0LogValue.lo = N3.frac (127037856327) (274877906944) := by simp only [q11EdgeS005G015082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G015082E0LogValue.hi = N3.frac (508151425313) (1099511627776) := by simp only [q11EdgeS005G015082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (127037856327 : Int) * 274877906944 = (127037856327 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G015082E0LogPositive.lo = q11EdgeS005G015082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (508151425313 : Int) * 1099511627776 = (508151425313 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G015082E0LogPositive.hi = q11EdgeS005G015082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G015082E0AtanMagnitude : Rat := ((260912745932037529 : Rat) / 417227179750000000)
def q11EdgeS005G015082E0AtanReduced : Rat := ((260912745932037529 : Rat) / 417227179750000000)
def q11EdgeS005G015082E0AtanRatio : Rat := ((-208030555521849884 : Rat) / 2451646956796112587)
def q11EdgeS005G015082E0AtanDown : Rat := ((-93297289031 : Rat) / 1099511627776)
def q11EdgeS005G015082E0AtanUp : Rat := ((-46648644515 : Rat) / 549755813888)
def q11EdgeS005G015082E0AtanIndex : Nat := 3
theorem q11EdgeS005G015082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G015082E0AtanArgument = q11EdgeS005G015082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G015082E0AtanArgument = N3.frac (260912745932037529) (417227179750000000) := by simp only [q11EdgeS005G015082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 417227179750000000 ≤ (260912745932037529 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G015082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082E0AtanMagnitude = N3.frac (260912745932037529) (417227179750000000) := by simp only [q11EdgeS005G015082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (260912745932037529 : Int) * 417227179750000000 = (260912745932037529 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082E0AtanArgument = q11EdgeS005G015082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G015082E0AtanMagnitude = q11EdgeS005G015082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G015082E0AtanMagnitude = N3.frac (260912745932037529) (417227179750000000) := by simp only [q11EdgeS005G015082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (260912745932037529 : Int) * 1 ≤ (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G015082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G015082E0AtanReduced = N3.frac (260912745932037529) (417227179750000000) := by simp only [q11EdgeS005G015082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (260912745932037529 : Int) * 417227179750000000 = (260912745932037529 : Int) * 417227179750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082E0AtanMagnitude = q11EdgeS005G015082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G015082E0AtanIndex_exact : atIdx q11EdgeS005G015082E0AtanReduced = q11EdgeS005G015082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G015082E0AtanReduced = N3.frac (260912745932037529) (417227179750000000) := by simp only [q11EdgeS005G015082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 417227179750000000 ≤ (260912745932037529 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 417227179750000000 ≤ (260912745932037529 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 417227179750000000 ≤ (260912745932037529 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G015082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G015082E0AtanIndex]
theorem q11EdgeS005G015082E0AtanRatio_exact : (q11EdgeS005G015082E0AtanReduced - (q11EdgeS005G015082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G015082E0AtanReduced * ((q11EdgeS005G015082E0AtanIndex : Rat) / 4)) = q11EdgeS005G015082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G015082E0AtanReduced = N3.frac (260912745932037529) (417227179750000000) := by simp only [q11EdgeS005G015082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G015082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G015082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G015082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G015082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((260912745932037529 : Int) * 4 - (3 : Int) * 417227179750000000) * (417227179750000000 : Int) = (-52007638880462471 : Int) * 417227179750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G015082E0AtanReduced - ((q11EdgeS005G015082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-52007638880462471) (417227179750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1668908719000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (260912745932037529 : Int) * (3 : Int) * (1668908719000000000 : Int) = (782738237796112587 : Int) * 417227179750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G015082E0AtanReduced * ((q11EdgeS005G015082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (782738237796112587) (1668908719000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1668908719000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1668908719000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1668908719000000000 + (782738237796112587 : Int) * 1) * (1668908719000000000 : Int) = (2451646956796112587 : Int) * 1 * 1668908719000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G015082E0AtanReduced * ((q11EdgeS005G015082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2451646956796112587) (1668908719000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (417227179750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1668908719000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2451646956796112587 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2451646956796112587 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-52007638880462471 : Int) * 1668908719000000000 * (2451646956796112587 : Int) = (-208030555521849884 : Int) * 417227179750000000 * (2451646956796112587 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G015082E0AtanReduced - ((q11EdgeS005G015082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082E0AtanReduced * ((q11EdgeS005G015082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-208030555521849884) (2451646956796112587) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G015082E0AtanRatio = N3.frac (-208030555521849884) (2451646956796112587) := by simp only [q11EdgeS005G015082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2451646956796112587 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2451646956796112587 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-208030555521849884 : Int) * 2451646956796112587 = (-208030555521849884 : Int) * 2451646956796112587 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G015082E0AtanReduced - ((q11EdgeS005G015082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G015082E0AtanReduced * ((q11EdgeS005G015082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G015082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G015082E0AtanDown_exact : rdn q11EdgeS005G015082E0AtanRatio = q11EdgeS005G015082E0AtanDown := by
  have hBridge1 : q11EdgeS005G015082E0AtanRatio = N3.frac (-208030555521849884) (2451646956796112587) := by simp only [q11EdgeS005G015082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2451646956796112587 : Nat) := by decide +kernel
  have hInt3 : (-93297289031 : Int) * 2451646956796112587 ≤ (-208030555521849884 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-208030555521849884 : Int) * 1099511627776 < ((-93297289031 : Int)+1) * 2451646956796112587 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G015082E0AtanRatio) = N3.frac (-93297289031) 1099511627776 := root129_rdn_cert (-93297289031 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-93297289031 : Int) * 1099511627776 = (-93297289031 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G015082E0AtanRatio) = q11EdgeS005G015082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G015082E0AtanUp_exact : rup q11EdgeS005G015082E0AtanRatio = q11EdgeS005G015082E0AtanUp := by
  have hBridge1 : q11EdgeS005G015082E0AtanRatio = N3.frac (-208030555521849884) (2451646956796112587) := by simp only [q11EdgeS005G015082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2451646956796112587 : Nat) := by decide +kernel
  have hInt3 : ((-93297289030 : Int)-1) * 2451646956796112587 < (-208030555521849884 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-208030555521849884 : Int) * 1099511627776 ≤ (-93297289030 : Int) * 2451646956796112587 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G015082E0AtanRatio) = N3.frac (-93297289030) 1099511627776 := root129_rup_cert (-93297289030 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G015082E0AtanUp = N3.frac (-46648644515) (549755813888) := by simp only [q11EdgeS005G015082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-93297289030 : Int) * 549755813888 = (-46648644515 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G015082E0AtanRatio) = q11EdgeS005G015082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G015082E0AtanH0 : Rat := ((8926113841583952214032417124647753249288954282942479420093124880377813303335166287184562954686035245359410465044187188065013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G015082E0AtanH1 : Rat := ((2456461668277707036864542259595756178426656223770598483487494771987698507127741889076705498416714107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G015082E0AtanH2 : Rat := ((1218162944069431503967587153693927911368633715822963867065289436758627759893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G015082E0AtanH3 : Rat := ((143883167858552305259378560149573468336125027242975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G015082E0AtanH4 : Rat := ((13219844558496115345497287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G015082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G015082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G015082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G015082E0AtanP1 : Rat := ((8704384140533952918961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G015082E0AtanP2 : Rat := ((75766303265979002238906773076746972233319521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G015082E0AtanP3 : Rat := ((659499008535273467449118442318613973666609110843196715380532337681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G015082E0AtanP4 : Rat := ((5740532710592300421286207547374480910188251432026072638852121427013383544918822879669441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G015082E0AtanP5 : Rat := ((49967801884296003990370843629272330813305652953017223680251263318421569508509388321486261819457389684741170801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G015082E0AtanP6 : Rat := ((434938942259008705869345491322264731764889078518743863480957123620010892442555738988857780631502679950020207132584695850966612457761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G015082E0AtanH6_exact : hsum (-q11EdgeS005G015082E0AtanDown ^ 2) 6 0 = q11EdgeS005G015082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge8 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (-8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G015082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G015082E0AtanH5_exact : hsum (-q11EdgeS005G015082E0AtanDown ^ 2) 5 1 = q11EdgeS005G015082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge8 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (-8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G015082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8704384140533952918961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH6)) = q11EdgeS005G015082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082E0AtanDown ^ 2) 5 0 q11EdgeS005G015082E0AtanH6 q11EdgeS005G015082E0AtanH5 q11EdgeS005G015082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4de55bb69df9471c : q11EdgeS005G015082E0AtanH4 = N3.frac (13219844558496115345497287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanH4_exact : hsum (-q11EdgeS005G015082E0AtanDown ^ 2) 4 2 = q11EdgeS005G015082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge8 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (-8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E0AtanH4 = N3.frac (13219844558496115345497287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4de55bb69df9471c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G015082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8704384140533952918961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8704384140533952918961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH5) = N3.frac (-8704384140533952918961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8704384140533952918961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13219844558496115345497287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH5)) = N3.frac (13219844558496115345497287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13219844558496115345497287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13219844558496115345497287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH5)) = q11EdgeS005G015082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082E0AtanDown ^ 2) 4 1 q11EdgeS005G015082E0AtanH5 q11EdgeS005G015082E0AtanH4 q11EdgeS005G015082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d533263268c3e29b : q11EdgeS005G015082E0AtanH3 = N3.frac (143883167858552305259378560149573468336125027242975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanH3_exact : hsum (-q11EdgeS005G015082E0AtanDown ^ 2) 3 3 = q11EdgeS005G015082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge8 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (-8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E0AtanH3 = N3.frac (143883167858552305259378560149573468336125027242975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d533263268c3e29b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082E0AtanH4 = N3.frac (13219844558496115345497287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4de55bb69df9471c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8704384140533952918961 : Int) * (13219844558496115345497287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-115070605315297663255176898476935801401756358807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH4) = N3.frac (-115070605315297663255176898476935801401756358807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-115070605315297663255176898476935801401756358807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143883167858552305259378560149573468336125027242975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH4)) = N3.frac (143883167858552305259378560149573468336125027242975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143883167858552305259378560149573468336125027242975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143883167858552305259378560149573468336125027242975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH4)) = q11EdgeS005G015082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082E0AtanDown ^ 2) 3 2 q11EdgeS005G015082E0AtanH4 q11EdgeS005G015082E0AtanH3 q11EdgeS005G015082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9dcfd3e6ee38f980 : q11EdgeS005G015082E0AtanH2 = N3.frac (1218162944069431503967587153693927911368633715822963867065289436758627759893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanH2_exact : hsum (-q11EdgeS005G015082E0AtanDown ^ 2) 2 4 = q11EdgeS005G015082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge8 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (-8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E0AtanH2 = N3.frac (1218162944069431503967587153693927911368633715822963867065289436758627759893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9dcfd3e6ee38f980
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082E0AtanH3 = N3.frac (143883167858552305259378560149573468336125027242975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d533263268c3e29b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8704384140533952918961 : Int) * (143883167858552305259378560149573468336125027242975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1252414364397767286727602864182924019962524942368014182596732147431548975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH3) = N3.frac (-1252414364397767286727602864182924019962524942368014182596732147431548975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1252414364397767286727602864182924019962524942368014182596732147431548975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218162944069431503967587153693927911368633715822963867065289436758627759893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH3)) = N3.frac (1218162944069431503967587153693927911368633715822963867065289436758627759893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218162944069431503967587153693927911368633715822963867065289436758627759893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218162944069431503967587153693927911368633715822963867065289436758627759893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH3)) = q11EdgeS005G015082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082E0AtanDown ^ 2) 2 3 q11EdgeS005G015082E0AtanH3 q11EdgeS005G015082E0AtanH2 q11EdgeS005G015082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c016f0d70ddb26d7 : q11EdgeS005G015082E0AtanH1 = N3.frac (2456461668277707036864542259595756178426656223770598483487494771987698507127741889076705498416714107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanH1_exact : hsum (-q11EdgeS005G015082E0AtanDown ^ 2) 1 5 = q11EdgeS005G015082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge8 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (-8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E0AtanH1 = N3.frac (2456461668277707036864542259595756178426656223770598483487494771987698507127741889076705498416714107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c016f0d70ddb26d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082E0AtanH2 = N3.frac (1218162944069431503967587153693927911368633715822963867065289436758627759893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9dcfd3e6ee38f980
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8704384140533952918961 : Int) * (1218162944069431503967587153693927911368633715822963867065289436758627759893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10603358210944108301707811030076513939467499551335465801338285046965276148897946199815711995031173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH2) = N3.frac (-10603358210944108301707811030076513939467499551335465801338285046965276148897946199815711995031173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10603358210944108301707811030076513939467499551335465801338285046965276148897946199815711995031173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456461668277707036864542259595756178426656223770598483487494771987698507127741889076705498416714107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH2)) = N3.frac (2456461668277707036864542259595756178426656223770598483487494771987698507127741889076705498416714107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456461668277707036864542259595756178426656223770598483487494771987698507127741889076705498416714107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456461668277707036864542259595756178426656223770598483487494771987698507127741889076705498416714107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH2)) = q11EdgeS005G015082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082E0AtanDown ^ 2) 1 4 q11EdgeS005G015082E0AtanH2 q11EdgeS005G015082E0AtanH1 q11EdgeS005G015082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6525c2f1b3c3a517 : q11EdgeS005G015082E0AtanH0 = N3.frac (8926113841583952214032417124647753249288954282942479420093124880377813303335166287184562954686035245359410465044187188065013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanH0_exact : hsum (-q11EdgeS005G015082E0AtanDown ^ 2) 0 6 = q11EdgeS005G015082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge8 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (-8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G015082E0AtanH0 = N3.frac (8926113841583952214032417124647753249288954282942479420093124880377813303335166287184562954686035245359410465044187188065013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6525c2f1b3c3a517
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G015082E0AtanH1 = N3.frac (2456461668277707036864542259595756178426656223770598483487494771987698507127741889076705498416714107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c016f0d70ddb26d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8704384140533952918961 : Int) * (2456461668277707036864542259595756178426656223770598483487494771987698507127741889076705498416714107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21381985987186049125342806342682895263476289210780051865109790035530706953188452207158194429642340565994025841382876482827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH1) = N3.frac (-21381985987186049125342806342682895263476289210780051865109790035530706953188452207158194429642340565994025841382876482827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21381985987186049125342806342682895263476289210780051865109790035530706953188452207158194429642340565994025841382876482827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926113841583952214032417124647753249288954282942479420093124880377813303335166287184562954686035245359410465044187188065013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH1)) = N3.frac (8926113841583952214032417124647753249288954282942479420093124880377813303335166287184562954686035245359410465044187188065013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926113841583952214032417124647753249288954282942479420093124880377813303335166287184562954686035245359410465044187188065013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926113841583952214032417124647753249288954282942479420093124880377813303335166287184562954686035245359410465044187188065013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G015082E0AtanDown ^ 2)) * q11EdgeS005G015082E0AtanH1)) = q11EdgeS005G015082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G015082E0AtanDown ^ 2) 0 5 q11EdgeS005G015082E0AtanH1 q11EdgeS005G015082E0AtanH0 q11EdgeS005G015082E0AtanH1_exact hBridge33
theorem q11EdgeS005G015082E0AtanP0_exact : (q11EdgeS005G015082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G015082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G015082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G015082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4febab32a9b190c5 : q11EdgeS005G015082E0AtanP1 = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanP1_exact : (q11EdgeS005G015082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G015082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G015082E0AtanP1 = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4febab32a9b190c5
  have hBridge2 : q11EdgeS005G015082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G015082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge10 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8704384140533952918961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082E0AtanP0 * (q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8704384140533952918961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8704384140533952918961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082E0AtanP0 * (q11EdgeS005G015082E0AtanDown ^ 2)) = q11EdgeS005G015082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E0AtanDown ^ 2) 0 q11EdgeS005G015082E0AtanP0 q11EdgeS005G015082E0AtanP1 q11EdgeS005G015082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab841b93e83c48e5 : q11EdgeS005G015082E0AtanP2 = N3.frac (75766303265979002238906773076746972233319521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanP2_exact : (q11EdgeS005G015082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G015082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G015082E0AtanP2 = N3.frac (75766303265979002238906773076746972233319521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab841b93e83c48e5
  have hBridge2 : q11EdgeS005G015082E0AtanP1 = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4febab32a9b190c5
  have hBridge3 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge10 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8704384140533952918961 : Int) * (8704384140533952918961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (75766303265979002238906773076746972233319521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082E0AtanP1 * (q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (75766303265979002238906773076746972233319521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75766303265979002238906773076746972233319521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (75766303265979002238906773076746972233319521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082E0AtanP1 * (q11EdgeS005G015082E0AtanDown ^ 2)) = q11EdgeS005G015082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E0AtanDown ^ 2) 1 q11EdgeS005G015082E0AtanP1 q11EdgeS005G015082E0AtanP2 q11EdgeS005G015082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d9f81c886935359f : q11EdgeS005G015082E0AtanP3 = N3.frac (659499008535273467449118442318613973666609110843196715380532337681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanP3_exact : (q11EdgeS005G015082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G015082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G015082E0AtanP3 = N3.frac (659499008535273467449118442318613973666609110843196715380532337681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d9f81c886935359f
  have hBridge2 : q11EdgeS005G015082E0AtanP2 = N3.frac (75766303265979002238906773076746972233319521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab841b93e83c48e5
  have hBridge3 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge10 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75766303265979002238906773076746972233319521 : Int) * (8704384140533952918961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (659499008535273467449118442318613973666609110843196715380532337681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082E0AtanP2 * (q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (659499008535273467449118442318613973666609110843196715380532337681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (659499008535273467449118442318613973666609110843196715380532337681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (659499008535273467449118442318613973666609110843196715380532337681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082E0AtanP2 * (q11EdgeS005G015082E0AtanDown ^ 2)) = q11EdgeS005G015082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E0AtanDown ^ 2) 2 q11EdgeS005G015082E0AtanP2 q11EdgeS005G015082E0AtanP3 q11EdgeS005G015082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ba4abe11f366280e : q11EdgeS005G015082E0AtanP4 = N3.frac (5740532710592300421286207547374480910188251432026072638852121427013383544918822879669441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanP4_exact : (q11EdgeS005G015082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G015082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G015082E0AtanP4 = N3.frac (5740532710592300421286207547374480910188251432026072638852121427013383544918822879669441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba4abe11f366280e
  have hBridge2 : q11EdgeS005G015082E0AtanP3 = N3.frac (659499008535273467449118442318613973666609110843196715380532337681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d9f81c886935359f
  have hBridge3 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge10 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (659499008535273467449118442318613973666609110843196715380532337681 : Int) * (8704384140533952918961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5740532710592300421286207547374480910188251432026072638852121427013383544918822879669441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082E0AtanP3 * (q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (5740532710592300421286207547374480910188251432026072638852121427013383544918822879669441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5740532710592300421286207547374480910188251432026072638852121427013383544918822879669441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5740532710592300421286207547374480910188251432026072638852121427013383544918822879669441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082E0AtanP3 * (q11EdgeS005G015082E0AtanDown ^ 2)) = q11EdgeS005G015082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E0AtanDown ^ 2) 3 q11EdgeS005G015082E0AtanP3 q11EdgeS005G015082E0AtanP4 q11EdgeS005G015082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0fab2231a7395ed1 : q11EdgeS005G015082E0AtanP5 = N3.frac (49967801884296003990370843629272330813305652953017223680251263318421569508509388321486261819457389684741170801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanP5_exact : (q11EdgeS005G015082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G015082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G015082E0AtanP5 = N3.frac (49967801884296003990370843629272330813305652953017223680251263318421569508509388321486261819457389684741170801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0fab2231a7395ed1
  have hBridge2 : q11EdgeS005G015082E0AtanP4 = N3.frac (5740532710592300421286207547374480910188251432026072638852121427013383544918822879669441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba4abe11f366280e
  have hBridge3 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge10 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5740532710592300421286207547374480910188251432026072638852121427013383544918822879669441 : Int) * (8704384140533952918961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (49967801884296003990370843629272330813305652953017223680251263318421569508509388321486261819457389684741170801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082E0AtanP4 * (q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (49967801884296003990370843629272330813305652953017223680251263318421569508509388321486261819457389684741170801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49967801884296003990370843629272330813305652953017223680251263318421569508509388321486261819457389684741170801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (49967801884296003990370843629272330813305652953017223680251263318421569508509388321486261819457389684741170801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082E0AtanP4 * (q11EdgeS005G015082E0AtanDown ^ 2)) = q11EdgeS005G015082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E0AtanDown ^ 2) 4 q11EdgeS005G015082E0AtanP4 q11EdgeS005G015082E0AtanP5 q11EdgeS005G015082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9af060614afd4c26 : q11EdgeS005G015082E0AtanP6 = N3.frac (434938942259008705869345491322264731764889078518743863480957123620010892442555738988857780631502679950020207132584695850966612457761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanP6_exact : (q11EdgeS005G015082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G015082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G015082E0AtanP6 = N3.frac (434938942259008705869345491322264731764889078518743863480957123620010892442555738988857780631502679950020207132584695850966612457761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9af060614afd4c26
  have hBridge2 : q11EdgeS005G015082E0AtanP5 = N3.frac (49967801884296003990370843629272330813305652953017223680251263318421569508509388321486261819457389684741170801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0fab2231a7395ed1
  have hBridge3 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93297289031 : Int) * (-93297289031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8704384140533952918961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G015082E0AtanDown ^ 2) = (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanDown) := pow_two q11EdgeS005G015082E0AtanDown
  have hBridge10 : (q11EdgeS005G015082E0AtanDown ^ 2) = N3.frac (8704384140533952918961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49967801884296003990370843629272330813305652953017223680251263318421569508509388321486261819457389684741170801 : Int) * (8704384140533952918961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (434938942259008705869345491322264731764889078518743863480957123620010892442555738988857780631502679950020207132584695850966612457761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G015082E0AtanP5 * (q11EdgeS005G015082E0AtanDown ^ 2)) = N3.frac (434938942259008705869345491322264731764889078518743863480957123620010892442555738988857780631502679950020207132584695850966612457761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (434938942259008705869345491322264731764889078518743863480957123620010892442555738988857780631502679950020207132584695850966612457761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (434938942259008705869345491322264731764889078518743863480957123620010892442555738988857780631502679950020207132584695850966612457761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G015082E0AtanP5 * (q11EdgeS005G015082E0AtanDown ^ 2)) = q11EdgeS005G015082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G015082E0AtanDown ^ 2) 5 q11EdgeS005G015082E0AtanP5 q11EdgeS005G015082E0AtanP6 q11EdgeS005G015082E0AtanP5_exact hBridge19
def q11EdgeS005G015082E0AtanSeries : QI := ⟨((-13088035109539476555986901666296028732281753249659652797344581183655780369853126803218265488729349991275651422197517048625841155473459443277464803624474474374879 : Rat) / (45045 * 2 ^ 520)), ((-13088035109398576182672164837477250074550203111474345575864580763963224718201490553989123407432961538031022881996923068014856359197333207843286868148310524631329 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G015082E0AtanShifted : QI := ⟨((8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G015082E0AtanPositive : QI := ⟨((8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G015082E0AtanValue : QI := ⟨((614462616723 : Rat) / 1099511627776), ((614462616725 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6e3de98979f67af8 : q11EdgeS005G015082E0AtanSeries.lo = N3.frac (-13088035109539476555986901666296028732281753249659652797344581183655780369853126803218265488729349991275651422197517048625841155473459443277464803624474474374879) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ae374e4acb5935d : q11EdgeS005G015082E0AtanSeries.hi = N3.frac (-13088035109398576182672164837477250074550203111474345575864580763963224718201490553989123407432961538031022881996923068014856359197333207843286868148310524631329) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanSeries_exact : atser q11EdgeS005G015082E0AtanRatio = q11EdgeS005G015082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G015082E0AtanRatio q11EdgeS005G015082E0AtanDown q11EdgeS005G015082E0AtanUp q11EdgeS005G015082E0AtanH0 q11EdgeS005G015082E0AtanP6 q11EdgeS005G015082E0AtanSeries
    q11EdgeS005G015082E0AtanDown_exact q11EdgeS005G015082E0AtanUp_exact q11EdgeS005G015082E0AtanH0_exact q11EdgeS005G015082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082E0AtanDown = N3.frac (-93297289031) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G015082E0AtanUp = N3.frac (-46648644515) (549755813888) := by simp only [q11EdgeS005G015082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G015082E0AtanH0 = N3.frac (8926113841583952214032417124647753249288954282942479420093124880377813303335166287184562954686035245359410465044187188065013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6525c2f1b3c3a517
  have hBridge7 : q11EdgeS005G015082E0AtanP6 = N3.frac (434938942259008705869345491322264731764889078518743863480957123620010892442555738988857780631502679950020207132584695850966612457761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9af060614afd4c26
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-93297289031 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G015082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-93297289031 : Int) * (8926113841583952214032417124647753249288954282942479420093124880377813303335166287184562954686035245359410465044187188065013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-832782223001867736563874794481815388963680962971429855604197540900586148241017885361905321224758386145749919632993654271368671479772403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanH0) = N3.frac (-832782223001867736563874794481815388963680962971429855604197540900586148241017885361905321224758386145749919632993654271368671479772403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G015082E0AtanDown) = N3.frac (93297289031) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-93297289031) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (93297289031 : Int) * (434938942259008705869345491322264731764889078518743863480957123620010892442555738988857780631502679950020207132584695850966612457761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (40578624206776155295037592426690035044966543096218499582240462526894553247581376344771260048130499235148123899139242106894858543202693296119591 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G015082E0AtanDown) * q11EdgeS005G015082E0AtanP6) = N3.frac (40578624206776155295037592426690035044966543096218499582240462526894553247581376344771260048130499235148123899139242106894858543202693296119591) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (40578624206776155295037592426690035044966543096218499582240462526894553247581376344771260048130499235148123899139242106894858543202693296119591 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (40578624206776155295037592426690035044966543096218499582240462526894553247581376344771260048130499235148123899139242106894858543202693296119591 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G015082E0AtanDown) * q11EdgeS005G015082E0AtanP6) / (13 : Rat)) = N3.frac (40578624206776155295037592426690035044966543096218499582240462526894553247581376344771260048130499235148123899139242106894858543202693296119591) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-832782223001867736563874794481815388963680962971429855604197540900586148241017885361905321224758386145749919632993654271368671479772403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (40578624206776155295037592426690035044966543096218499582240462526894553247581376344771260048130499235148123899139242106894858543202693296119591 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13088035109539476555986901666296028732281753249659652797344581183655780369853126803218265488729349991275651422197517048625841155473459443277464803624474474374879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanH0) - (((-q11EdgeS005G015082E0AtanDown) * q11EdgeS005G015082E0AtanP6) / (13 : Rat))) = N3.frac (-13088035109539476555986901666296028732281753249659652797344581183655780369853126803218265488729349991275651422197517048625841155473459443277464803624474474374879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-832782223001867736563874794481815388963680962971429855604197540900586148241017885361905321224758386145749919632993654271368671479772403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (40578624206776155295037592426690035044966543096218499582240462526894553247581376344771260048130499235148123899139242106894858543202693296119591 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13088035109539195346121148707539834121766236287716791179200924389453675443447815423964259749791280726443517877837817472127220120525658661907760408959932365609249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanH0) + (((-q11EdgeS005G015082E0AtanDown) * q11EdgeS005G015082E0AtanP6) / (13 : Rat))) = N3.frac (-13088035109539195346121148707539834121766236287716791179200924389453675443447815423964259749791280726443517877837817472127220120525658661907760408959932365609249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-46648644515 : Int) * 1099511627776 - (-93297289031 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G015082E0AtanUp - q11EdgeS005G015082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13088035109539195346121148707539834121766236287716791179200924389453675443447815423964259749791280726443517877837817472127220120525658661907760408959932365609249 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13088035109398576182672164837477250074550203111474345575864580763963224718201490553989123407432961538031022881996923068014856359197333207843286868148310524631329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanH0) + (((-q11EdgeS005G015082E0AtanDown) * q11EdgeS005G015082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G015082E0AtanUp - q11EdgeS005G015082E0AtanDown)) = N3.frac (-13088035109398576182672164837477250074550203111474345575864580763963224718201490553989123407432961538031022881996923068014856359197333207843286868148310524631329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G015082E0AtanSeries.lo = N3.frac (-13088035109539476555986901666296028732281753249659652797344581183655780369853126803218265488729349991275651422197517048625841155473459443277464803624474474374879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e3de98979f67af8
  have hBridge53 : q11EdgeS005G015082E0AtanSeries.hi = N3.frac (-13088035109398576182672164837477250074550203111474345575864580763963224718201490553989123407432961538031022881996923068014856359197333207843286868148310524631329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ae374e4acb5935d
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13088035109539476555986901666296028732281753249659652797344581183655780369853126803218265488729349991275651422197517048625841155473459443277464803624474474374879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13088035109539476555986901666296028732281753249659652797344581183655780369853126803218265488729349991275651422197517048625841155473459443277464803624474474374879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanH0) - (((-q11EdgeS005G015082E0AtanDown) * q11EdgeS005G015082E0AtanP6) / (13 : Rat))) = q11EdgeS005G015082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13088035109398576182672164837477250074550203111474345575864580763963224718201490553989123407432961538031022881996923068014856359197333207843286868148310524631329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13088035109398576182672164837477250074550203111474345575864580763963224718201490553989123407432961538031022881996923068014856359197333207843286868148310524631329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G015082E0AtanDown * q11EdgeS005G015082E0AtanH0) + (((-q11EdgeS005G015082E0AtanDown) * q11EdgeS005G015082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G015082E0AtanUp - q11EdgeS005G015082E0AtanDown)) = q11EdgeS005G015082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_37efd20e08b282ec : q11EdgeS005G015082E0AtanShifted.lo = N3.frac (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d497c612e6169b5 : q11EdgeS005G015082E0AtanShifted.hi = N3.frac (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanShifted_exact : atanS q11EdgeS005G015082E0AtanReduced = q11EdgeS005G015082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G015082E0AtanReduced q11EdgeS005G015082E0AtanRatio q11EdgeS005G015082E0AtanIndex q11EdgeS005G015082E0AtanSeries q11EdgeS005G015082E0AtanShifted
    q11EdgeS005G015082E0AtanIndex_exact q11EdgeS005G015082E0AtanRatio_exact q11EdgeS005G015082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G015082E0AtanSeries.lo = N3.frac (-13088035109539476555986901666296028732281753249659652797344581183655780369853126803218265488729349991275651422197517048625841155473459443277464803624474474374879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e3de98979f67af8
  have hBridge9 : q11EdgeS005G015082E0AtanSeries.hi = N3.frac (-13088035109398576182672164837477250074550203111474345575864580763963224718201490553989123407432961538031022881996923068014856359197333207843286868148310524631329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ae374e4acb5935d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13088035109539476555986901666296028732281753249659652797344581183655780369853126803218265488729349991275651422197517048625841155473459443277464803624474474374879 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G015082E0AtanSeries.lo) = N3.frac (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13088035109398576182672164837477250074550203111474345575864580763963224718201490553989123407432961538031022881996923068014856359197333207843286868148310524631329 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G015082E0AtanSeries.hi) = N3.frac (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G015082E0AtanShifted.lo = N3.frac (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37efd20e08b282ec
  have hBridge21 : q11EdgeS005G015082E0AtanShifted.hi = N3.frac (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d497c612e6169b5
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G015082E0AtanSeries.lo) = q11EdgeS005G015082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G015082E0AtanSeries.hi) = q11EdgeS005G015082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G015082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1ab5836754c832cf : q11EdgeS005G015082E0AtanPositive.lo = N3.frac (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9911c85933a7329c : q11EdgeS005G015082E0AtanPositive.hi = N3.frac (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G015082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G015082E0AtanPositive_exact : atanP q11EdgeS005G015082E0AtanMagnitude = q11EdgeS005G015082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G015082E0AtanMagnitude q11EdgeS005G015082E0AtanReduced q11EdgeS005G015082E0AtanShifted q11EdgeS005G015082E0AtanPositive
    q11EdgeS005G015082E0AtanReduced_exact q11EdgeS005G015082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082E0AtanMagnitude = N3.frac (260912745932037529) (417227179750000000) := by simp only [q11EdgeS005G015082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (260912745932037529 : Int) * 1 ≤ (1 : Int) * 417227179750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G015082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082E0AtanShifted.lo = N3.frac (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37efd20e08b282ec
  have hBridge10 : q11EdgeS005G015082E0AtanShifted.hi = N3.frac (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d497c612e6169b5
  have hBridge11 : q11EdgeS005G015082E0AtanPositive.lo = N3.frac (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ab5836754c832cf
  have hBridge12 : q11EdgeS005G015082E0AtanPositive.hi = N3.frac (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9911c85933a7329c
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G015082E0AtanShifted.lo = q11EdgeS005G015082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G015082E0AtanShifted.hi = q11EdgeS005G015082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G015082E0AtanValue_exact : atanI q11EdgeS005G015082E0AtanArgument = q11EdgeS005G015082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G015082E0AtanArgument q11EdgeS005G015082E0AtanMagnitude q11EdgeS005G015082E0AtanPositive q11EdgeS005G015082E0AtanValue
    q11EdgeS005G015082E0AtanMagnitude_exact q11EdgeS005G015082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082E0AtanArgument = N3.frac (260912745932037529) (417227179750000000) := by simp only [q11EdgeS005G015082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (417227179750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 417227179750000000 ≤ (260912745932037529 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G015082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G015082E0AtanPositive.lo = N3.frac (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ab5836754c832cf
  have hBridge10 : q11EdgeS005G015082E0AtanPositive.hi = N3.frac (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9911c85933a7329c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (614462616723 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13947975491778513773227577732927485304134947570460026372803855531417730513663663813679204189379571588568576081656894642587079795716792267638051854253472888951779390051355459584 rfl
  have hInt13 : (8240243829192627408408979936158816610258652078993456897351328695547022722270527338396385494483064532544074827634927283702634208298188395589635462232298852417012854589258294609 : Int) * 1099511627776 < ((614462616723 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 797012501489657280246835256432435077024916525940958971423630436171304172241192718792485941502463687317592986995699697273939336394148485370666498272871303048220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS005G015082E0AtanPositive.lo) = N3.frac (614462616723) 1099511627776 := root129_rdn_cert (614462616723 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((614462616725 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13977462499609976971316992209615413259051958207743173572043279841497191776392513890659469622923192946064191487144154670288550905934701109172321736715708262257545094519718936575 rfl
  have hInt17 : (8240243829206064715143956631612371747419642793918518876665746656309049818802845744738763011958618251271049209053860350149459326596665650748948570242675550706294575566296357551 : Int) * 1099511627776 ≤ (614462616725 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 767525493658194082157420779744507122107905888657811772184206126091842909512342641812220507958842329821977581508439669572468226176239643836396615810635929742454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS005G015082E0AtanPositive.hi) = N3.frac (614462616725) 1099511627776 := root129_rup_cert (614462616725 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G015082E0AtanValue.lo = N3.frac (614462616723) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G015082E0AtanValue.hi = N3.frac (614462616725) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (614462616723 : Int) * 1099511627776 = (614462616723 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G015082E0AtanPositive.lo) = q11EdgeS005G015082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (614462616725 : Int) * 1099511627776 = (614462616725 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G015082E0AtanPositive.hi) = q11EdgeS005G015082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G015082E0 : EV := ⟨⟨((5726618805 : Rat) / 68719476736), ((91625900885 : Rat) / 1099511627776)⟩, ⟨((127037856327 : Rat) / 549755813888), ((508151425313 : Rat) / 2199023255552)⟩, ⟨((614462616723 : Rat) / 1099511627776), ((614462616725 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G015082E0AtU_exact : edge q11EdgeS005G015082E0U q11EdgeS005G015082Y = q11EdgeS005G015082E0 := by
  refine q11Edge082_exact q11EdgeS005G015082E0U q11EdgeS005G015082Y q11EdgeS005G015082E0LogArgument q11EdgeS005G015082E0AtanArgument q11EdgeS005G015082E0LogValue q11EdgeS005G015082E0AtanValue q11EdgeS005G015082E0
    q11EdgeS005G015082E0LogArgument_exact q11EdgeS005G015082E0AtanArgument_exact q11EdgeS005G015082E0LogValue_exact q11EdgeS005G015082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G015082E0U = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 390560945858605000 ≤ (260912745932037529 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G015082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (78112189171721 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 78112189171721 ≤ (83445435950000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G015082E0LogValue.lo = N3.frac (127037856327) (274877906944) := by simp only [q11EdgeS005G015082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G015082E0LogValue.hi = N3.frac (508151425313) (1099511627776) := by simp only [q11EdgeS005G015082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (127037856327 : Int) * (549755813888 : Int) = (127037856327 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.lo) = N3.frac (127037856327) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (508151425313 : Int) * (2199023255552 : Int) = (508151425313 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.hi) = N3.frac (508151425313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G015082E0AtanValue.lo = N3.frac (614462616723) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G015082E0AtanValue.hi = N3.frac (614462616725) (1099511627776) := by simp only [q11EdgeS005G015082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((127037856327 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-422717957561 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.lo) - (1 : Rat)) = N3.frac (-422717957561) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (260912745932037529 : Int) * (-422717957561 : Int) * (214713150663364494743306240000 : Int) = (-110292503062023015574081306769 : Int) * 390560945858605000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.lo) - (1 : Rat))) = N3.frac (-110292503062023015574081306769) (214713150663364494743306240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (83445435950000 : Int) * (614462616723 : Int) * (5367828766584112368582656 : Int) = (3204631307964280961990625 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G015082Y * q11EdgeS005G015082E0AtanValue.lo) = N3.frac (3204631307964280961990625) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (214713150663364494743306240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-110292503062023015574081306769 : Int) * 5367828766584112368582656 + (3204631307964280961990625 : Int) * 214713150663364494743306240000) * (214713150663364494743306240000 : Int) = (17892749256548222905543693231 : Int) * 214713150663364494743306240000 * 5367828766584112368582656 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082E0AtanValue.lo)) = N3.frac (17892749256548222905543693231) (214713150663364494743306240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((508151425313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1690871830239 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1690871830239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (260912745932037529 : Int) * (-1690871830239 : Int) * (858852602653457978973224960000 : Int) = (-441170012246787498566665039431 : Int) * 390560945858605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.hi) - (1 : Rat))) = N3.frac (-441170012246787498566665039431) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (83445435950000 : Int) * (614462616725 : Int) * (5367828766584112368582656 : Int) = (3204631307974711641484375 : Int) * 78112189171721 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G015082Y * q11EdgeS005G015082E0AtanValue.hi) = N3.frac (3204631307974711641484375) (5367828766584112368582656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5367828766584112368582656 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (858852602653457978973224960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-441170012246787498566665039431 : Int) * 5367828766584112368582656 + (3204631307974711641484375 : Int) * 858852602653457978973224960000) * (858852602653457978973224960000 : Int) = (71570997029166364070834960569 : Int) * 858852602653457978973224960000 * 5367828766584112368582656 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082E0AtanValue.hi)) = N3.frac (71570997029166364070834960569) (858852602653457978973224960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (214713150663364494743306240000 : Nat) := by decide +kernel
  have hInt79 : (91625900880 : Int) * 214713150663364494743306240000 ≤ (17892749256548222905543693231 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (17892749256548222905543693231 : Int) * 1099511627776 < ((91625900880 : Int)+1) * 214713150663364494743306240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082E0AtanValue.lo))) = N3.frac (91625900880) 1099511627776 := root129_rdn_cert (91625900880 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (858852602653457978973224960000 : Nat) := by decide +kernel
  have hInt83 : ((91625900885 : Int)-1) * 858852602653457978973224960000 < (71570997029166364070834960569 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (71570997029166364070834960569 : Int) * 1099511627776 ≤ (91625900885 : Int) * 858852602653457978973224960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082E0AtanValue.hi))) = N3.frac (91625900885) 1099511627776 := root129_rup_cert (91625900885 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G015082E0.g.lo = N3.frac (5726618805) (68719476736) := by simp only [q11EdgeS005G015082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (91625900880 : Int) * 68719476736 = (5726618805 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082E0AtanValue.lo))) = q11EdgeS005G015082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G015082E0.g.hi = N3.frac (91625900885) (1099511627776) := by simp only [q11EdgeS005G015082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (91625900885 : Int) * 1099511627776 = (91625900885 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G015082Y * q11EdgeS005G015082E0AtanValue.hi))) = q11EdgeS005G015082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G015082E0.l.lo = N3.frac (127037856327) (549755813888) := by simp only [q11EdgeS005G015082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (127037856327 : Int) * 549755813888 = (127037856327 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.lo) = q11EdgeS005G015082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G015082E0.l.hi = N3.frac (508151425313) (2199023255552) := by simp only [q11EdgeS005G015082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (508151425313 : Int) * 2199023255552 = (508151425313 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G015082E0LogValue.hi) = q11EdgeS005G015082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G015082E0.a.lo = N3.frac (614462616723) (1099511627776) := by simp only [q11EdgeS005G015082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (614462616723 : Int) * 1099511627776 = (614462616723 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G015082E0AtanValue.lo = q11EdgeS005G015082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G015082E0.a.hi = N3.frac (614462616725) (1099511627776) := by simp only [q11EdgeS005G015082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (614462616725 : Int) * 1099511627776 = (614462616725 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G015082E0AtanValue.hi = q11EdgeS005G015082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G015082E0_exact : edge (q11EdgeS005G015082X) q11EdgeS005G015082Y = q11EdgeS005G015082E0 := by
  rw [q11EdgeS005G015082E0U_exact]
  exact q11EdgeS005G015082E0AtU_exact

end Li2Lean.P0.Q11Data
end
