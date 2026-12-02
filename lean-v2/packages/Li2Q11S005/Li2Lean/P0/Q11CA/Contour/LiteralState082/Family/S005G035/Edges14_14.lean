/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G035.Coordinates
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

def q11EdgeS005G035082E0U : Rat := ((-30645698831623649231 : Rat) / 257224193286442405000)
def q11EdgeS005G035082E0LogArgument : Rat := ((5103288792858056024769272936285326891361 : Rat) / 66164285611861082016257581382184025000000)
def q11EdgeS005G035082E0AtanArgument : Rat := ((-30645698831623649231 : Rat) / 64530070013750000000)
theorem q11EdgeS005G035082E0U_exact : q11EdgeS005G035082X = q11EdgeS005G035082E0U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E0U = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30645698831623649231 : Int) * 257224193286442405000 = (-30645698831623649231 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082X = q11EdgeS005G035082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G035082E0LogArgument_exact : q11EdgeS005G035082E0U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082E0LogArgument := by
  have hBridge1 : q11EdgeS005G035082E0U = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30645698831623649231 : Int) * (-30645698831623649231 : Int) * (66164285611861082016257581382184025000000 : Int) = (939158856878579099580210436285326891361 : Int) * 257224193286442405000 * 257224193286442405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E0U * q11EdgeS005G035082E0U) = N3.frac (939158856878579099580210436285326891361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0U ^ 2) = (q11EdgeS005G035082E0U * q11EdgeS005G035082E0U) := pow_two q11EdgeS005G035082E0U
  have hBridge8 : (q11EdgeS005G035082E0U ^ 2) = N3.frac (939158856878579099580210436285326891361) (66164285611861082016257581382184025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12906014002750000 : Int) * (12906014002750000 : Int) * (2646571424474443280650303255287361 : Int) = (166565197439179077007562500000000 : Int) * 51444838657288481 * 51444838657288481 := by decide +kernel
  have hBridge14 : (q11EdgeS005G035082Y * q11EdgeS005G035082Y) = N3.frac (166565197439179077007562500000000) (2646571424474443280650303255287361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G035082Y ^ 2) = (q11EdgeS005G035082Y * q11EdgeS005G035082Y) := pow_two q11EdgeS005G035082Y
  have hBridge16 : (q11EdgeS005G035082Y ^ 2) = N3.frac (166565197439179077007562500000000) (2646571424474443280650303255287361) := hBridge15.trans hBridge14
  have hInt17 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((939158856878579099580210436285326891361 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 66164285611861082016257581382184025000000) * (66164285611861082016257581382184025000000 : Int) = (5103288792858056024769272936285326891361 : Int) * 66164285611861082016257581382184025000000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082E0U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (5103288792858056024769272936285326891361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082E0LogArgument = N3.frac (5103288792858056024769272936285326891361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5103288792858056024769272936285326891361 : Int) * 66164285611861082016257581382184025000000 = (5103288792858056024769272936285326891361 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082E0U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082E0AtanArgument_exact : q11EdgeS005G035082E0U / q11EdgeS005G035082Y = q11EdgeS005G035082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G035082E0U = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30645698831623649231 : Int) * 51444838657288481 * (64530070013750000000 : Int) = (-30645698831623649231 : Int) * 257224193286442405000 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E0U / q11EdgeS005G035082Y) = N3.frac (-30645698831623649231) (64530070013750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082E0AtanArgument = N3.frac (-30645698831623649231) (64530070013750000000) := by simp only [q11EdgeS005G035082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-30645698831623649231 : Int) * 64530070013750000000 = (-30645698831623649231 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082E0U / q11EdgeS005G035082Y) = q11EdgeS005G035082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082E0LogK : Int := -4
def q11EdgeS005G035082E0LogDown : Rat := ((1356895265355 : Rat) / 1099511627776)
def q11EdgeS005G035082E0LogUp : Rat := ((339223816339 : Rat) / 274877906944)
def q11EdgeS005G035082E0LogY : Rat := ((257383637579 : Rat) / 2456406893131)
theorem q11EdgeS005G035082E0LogK_exact : logRed q11EdgeS005G035082E0LogArgument = q11EdgeS005G035082E0LogK := by
  have hBridge1 : q11EdgeS005G035082E0LogArgument = N3.frac (5103288792858056024769272936285326891361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66164285611861082016257581382184025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-13659022117862990505472050269694418137759 : Int) * 5103288792858056024769272936285326891361 + (1053528105848610951962944626206005022005 : Int) * 66164285611861082016257581382184025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082E0LogArgument.num = (5103288792858056024769272936285326891361 : Int) ∧ q11EdgeS005G035082E0LogArgument.den = (66164285611861082016257581382184025000000 : Nat) := N3.canonical hInt2 (-13659022117862990505472050269694418137759) (1053528105848610951962944626206005022005) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 5103288792858056024769272936285326891361 := by decide +kernel
  have hInt6 : (5103288792858056024769272936285326891361 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5103288792858056024769272936285326891361 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 66164285611861082016257581382184025000000 := by decide +kernel
  have hInt9 : (66164285611861082016257581382184025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 66164285611861082016257581382184025000000 = 135 := N3.log2 hInt8 hInt9
  have hInt11 : (-4 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 4) = 16 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 16) = N3.frac (1) (16) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-4 : Int) = ((1 : Rat) / 16) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 4 = ((1 : Rat) / 16); rw [hBridge13]
  have hBridge16 : pow2z (-4 : Int) = ((1 : Rat) / 16) := hBridge15
  have hBridge17 : pow2z (-4 : Int) = N3.frac (1) (16) := hBridge16.trans hBridge14
  have hInt18 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5103288792858056024769272936285326891361 : Int) * 16 * (4135267850741317626016098836386501562500 : Int) = (5103288792858056024769272936285326891361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082E0LogArgument / pow2z (-4 : Int)) = N3.frac (5103288792858056024769272936285326891361) (4135267850741317626016098836386501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (4135267850741317626016098836386501562500 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (5103288792858056024769272936285326891361 : Int) * 3 ≤ (4 : Int) * 4135267850741317626016098836386501562500 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082E0LogArgument / pow2z (-4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (4135267850741317626016098836386501562500 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 4135267850741317626016098836386501562500 ≤ (5103288792858056024769272936285326891361 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082E0LogArgument / pow2z (-4 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (131 : Int) - 135 = -4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082E0LogArgument.den : Int) = -4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5103288792858056024769272936285326891361 : Int) - (Nat.log2 66164285611861082016257581382184025000000 : Int)) = -4
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G035082E0LogArgument (-4) he hBridge43 hBridge47
theorem q11EdgeS005G035082E0LogDown_exact : rdn (q11EdgeS005G035082E0LogArgument / pow2z q11EdgeS005G035082E0LogK) = q11EdgeS005G035082E0LogDown := by
  have hInt1 : (-4 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 4) = 16 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 16) = N3.frac (1) (16) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-4 : Int) = ((1 : Rat) / 16) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 4 = ((1 : Rat) / 16); rw [hBridge3]
  have hBridge6 : pow2z (-4 : Int) = ((1 : Rat) / 16) := hBridge5
  have hBridge7 : pow2z (-4 : Int) = N3.frac (1) (16) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G035082E0LogK = pow2z (-4 : Int) := by simp only [q11EdgeS005G035082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G035082E0LogK = N3.frac (1) (16) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G035082E0LogArgument = N3.frac (5103288792858056024769272936285326891361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5103288792858056024769272936285326891361 : Int) * 16 * (4135267850741317626016098836386501562500 : Int) = (5103288792858056024769272936285326891361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082E0LogArgument / pow2z q11EdgeS005G035082E0LogK) = N3.frac (5103288792858056024769272936285326891361) (4135267850741317626016098836386501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (4135267850741317626016098836386501562500 : Nat) := by decide +kernel
  have hInt18 : (1356895265355 : Int) * 4135267850741317626016098836386501562500 ≤ (5103288792858056024769272936285326891361 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (5103288792858056024769272936285326891361 : Int) * 1099511627776 < ((1356895265355 : Int)+1) * 4135267850741317626016098836386501562500 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G035082E0LogArgument / pow2z q11EdgeS005G035082E0LogK)) = N3.frac (1356895265355) 1099511627776 := root129_rdn_cert (1356895265355 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082E0LogDown = N3.frac (1356895265355) (1099511627776) := by simp only [q11EdgeS005G035082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1356895265355 : Int) * 1099511627776 = (1356895265355 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G035082E0LogArgument / pow2z q11EdgeS005G035082E0LogK)) = q11EdgeS005G035082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G035082E0LogUp_exact : rup (q11EdgeS005G035082E0LogArgument / pow2z q11EdgeS005G035082E0LogK) = q11EdgeS005G035082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (16 : Int) = (1 : Int) * 1 * (16 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (16 : Rat)) = N3.frac (1) (16) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-4 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-4 : Int)).toNat = 4 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 4 = 16 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 4 = 16 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-4 : Int) = ((1 : Rat) / (16 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-4 : Int) = N3.frac (1) (16) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G035082E0LogK = pow2z (-4 : Int) := by simp only [q11EdgeS005G035082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G035082E0LogK = N3.frac (1) (16) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G035082E0LogArgument = N3.frac (5103288792858056024769272936285326891361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5103288792858056024769272936285326891361 : Int) * 16 * (4135267850741317626016098836386501562500 : Int) = (5103288792858056024769272936285326891361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082E0LogArgument / pow2z q11EdgeS005G035082E0LogK) = N3.frac (5103288792858056024769272936285326891361) (4135267850741317626016098836386501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (4135267850741317626016098836386501562500 : Nat) := by decide +kernel
  have hInt25 : ((1356895265356 : Int)-1) * 4135267850741317626016098836386501562500 < (5103288792858056024769272936285326891361 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (5103288792858056024769272936285326891361 : Int) * 1099511627776 ≤ (1356895265356 : Int) * 4135267850741317626016098836386501562500 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G035082E0LogArgument / pow2z q11EdgeS005G035082E0LogK)) = N3.frac (1356895265356) 1099511627776 := root129_rup_cert (1356895265356 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G035082E0LogUp = N3.frac (339223816339) (274877906944) := by simp only [q11EdgeS005G035082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1356895265356 : Int) * 274877906944 = (339223816339 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G035082E0LogArgument / pow2z q11EdgeS005G035082E0LogK)) = q11EdgeS005G035082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G035082E0LogY_exact : logCoordinate q11EdgeS005G035082E0LogDown = q11EdgeS005G035082E0LogY := by
  have hBridge1 : q11EdgeS005G035082E0LogDown = N3.frac (1356895265355) (1099511627776) := by simp only [q11EdgeS005G035082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1356895265355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (257383637579 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082E0LogDown - (1 : Rat)) = N3.frac (257383637579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1356895265355 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2456406893131 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082E0LogDown + (1 : Rat)) = N3.frac (2456406893131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (257383637579 : Int) * 1099511627776 * (2456406893131 : Int) = (257383637579 : Int) * 1099511627776 * (2456406893131 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082E0LogDown - (1 : Rat)) / (q11EdgeS005G035082E0LogDown + (1 : Rat))) = N3.frac (257383637579) (2456406893131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082E0LogDown = ((q11EdgeS005G035082E0LogDown - (1 : Rat)) / (q11EdgeS005G035082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082E0LogDown = N3.frac (257383637579) (2456406893131) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (257383637579 : Int) * 2456406893131 = (257383637579 : Int) * 2456406893131 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082E0LogDown = q11EdgeS005G035082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082E0LogH0 : Rat := ((27816551830528590466143944427588413494375505722194271367992019791521199049188934896309999624254252375843760499025951217119016588 : Rat) / 27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465)
def q11EdgeS005G035082E0LogH1 : Rat := ((1541197880963948156061308132037812745343430234111658956692104432131932448189716173851145553926447846403 : Rat) / 4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065)
def q11EdgeS005G035082E0LogH2 : Rat := ((153446397286285307713032781027289780325279513883565301203356008171813852831328 : Rat) / 761211049042256193251864046295890117541891470305147948823024130394731510903665)
def q11EdgeS005G035082E0LogH3 : Rat := ((3635483965768003111988362223745463417519082512320959 : Rat) / 25231000041171537285651146893081332647991391531481253)
def q11EdgeS005G035082E0LogH4 : Rat := ((66969500102876994793645940 : Rat) / 597359547637527713443332939)
def q11EdgeS005G035082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082E0LogP1 : Rat := ((66246336893398020981241 : Rat) / 6033934824621492054983161)
def q11EdgeS005G035082E0LogP2 : Rat := ((4388577151793587757476705859149934048473900081 : Rat) / 36408369467779996083190688157404520415571993551921)
def q11EdgeS005G035082E0LogP3 : Rat := ((290727160480387159563170952747436260774192567971660005701817809380521 : Rat) / 219685728439323576696064659825653713576303454633520331550656314688234202281)
def q11EdgeS005G035082E0LogP4 : Rat := ((19259609417244719001180983025243356612829325283267838498410493207278322977208297062771806561 : Rat) / 1325569367302374635248847279187323277052915431466816536696405506119963936962521990557869201722790241)
def q11EdgeS005G035082E0LogP5 : Rat := ((1275878573890054787415924013598661097785167174097098699296123013373802324089375291169580828698004807591679461722201 : Rat) / 7998399167817276079629798859610717186195719446725325119772744529751557766312682913084100340672213648418155071725225190131801)
def q11EdgeS005G035082E0LogP6 : Rat := ((84522281840988789431306886446684152112290634871265450017892417415236320979821207547687239016696165684621083410894401088883310141774231441 : Rat) / 48261819279916223741082804098765185733992878590405562447369169793590704855495202532628310881281418143335549377232921323187764489238021657364425602961)
theorem q11EdgeS005G035082E0LogH6_exact : hsum (q11EdgeS005G035082E0LogY ^ 2) 6 0 = q11EdgeS005G035082E0LogH6 := by
  have hBridge1 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge8 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082E0LogH5_exact : hsum (q11EdgeS005G035082E0LogY ^ 2) 5 1 = q11EdgeS005G035082E0LogH5 := by
  have hBridge1 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge8 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (66246336893398020981241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6033934824621492054983161 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH6)) = q11EdgeS005G035082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082E0LogY ^ 2) 5 0 q11EdgeS005G035082E0LogH6 q11EdgeS005G035082E0LogH5 q11EdgeS005G035082E0LogH6_exact hBridge32
theorem q11EdgeS005G035082E0LogH4_exact : hsum (q11EdgeS005G035082E0LogY ^ 2) 4 2 = q11EdgeS005G035082E0LogH4 := by
  have hBridge1 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge8 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E0LogH4 = N3.frac (66969500102876994793645940) (597359547637527713443332939) := by simp only [q11EdgeS005G035082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66373283070836412604814771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (66246336893398020981241 : Int) * (1 : Int) * (66373283070836412604814771 : Int) = (66246336893398020981241 : Int) * 6033934824621492054983161 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH5) = N3.frac (66246336893398020981241) (66373283070836412604814771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66373283070836412604814771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (597359547637527713443332939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66373283070836412604814771 + (66246336893398020981241 : Int) * 9) * (597359547637527713443332939 : Int) = (66969500102876994793645940 : Int) * 9 * 66373283070836412604814771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH5)) = N3.frac (66969500102876994793645940) (597359547637527713443332939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (597359547637527713443332939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (597359547637527713443332939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (66969500102876994793645940 : Int) * 597359547637527713443332939 = (66969500102876994793645940 : Int) * 597359547637527713443332939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH5)) = q11EdgeS005G035082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082E0LogY ^ 2) 4 1 q11EdgeS005G035082E0LogH5 q11EdgeS005G035082E0LogH4 q11EdgeS005G035082E0LogH5_exact hBridge32
theorem q11EdgeS005G035082E0LogH3_exact : hsum (q11EdgeS005G035082E0LogY ^ 2) 3 3 = q11EdgeS005G035082E0LogH3 := by
  have hBridge1 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge8 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E0LogH3 = N3.frac (3635483965768003111988362223745463417519082512320959) (25231000041171537285651146893081332647991391531481253) := by simp only [q11EdgeS005G035082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082E0LogH4 = N3.frac (66969500102876994793645940) (597359547637527713443332939) := by simp only [q11EdgeS005G035082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (597359547637527713443332939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3604428577310219612235878127583047521141627361640179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (66246336893398020981241 : Int) * (66969500102876994793645940 : Int) * (3604428577310219612235878127583047521141627361640179 : Int) = (4436484065397642821783442308916556625350735811540 : Int) * 6033934824621492054983161 * 597359547637527713443332939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH4) = N3.frac (4436484065397642821783442308916556625350735811540) (3604428577310219612235878127583047521141627361640179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3604428577310219612235878127583047521141627361640179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25231000041171537285651146893081332647991391531481253 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3604428577310219612235878127583047521141627361640179 + (4436484065397642821783442308916556625350735811540 : Int) * 7) * (25231000041171537285651146893081332647991391531481253 : Int) = (3635483965768003111988362223745463417519082512320959 : Int) * 7 * 3604428577310219612235878127583047521141627361640179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH4)) = N3.frac (3635483965768003111988362223745463417519082512320959) (25231000041171537285651146893081332647991391531481253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25231000041171537285651146893081332647991391531481253 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25231000041171537285651146893081332647991391531481253 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3635483965768003111988362223745463417519082512320959 : Int) * 25231000041171537285651146893081332647991391531481253 = (3635483965768003111988362223745463417519082512320959 : Int) * 25231000041171537285651146893081332647991391531481253 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH4)) = q11EdgeS005G035082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082E0LogY ^ 2) 3 2 q11EdgeS005G035082E0LogH4 q11EdgeS005G035082E0LogH3 q11EdgeS005G035082E0LogH4_exact hBridge32
theorem q11EdgeS005G035082E0LogH2_exact : hsum (q11EdgeS005G035082E0LogY ^ 2) 2 4 = q11EdgeS005G035082E0LogH2 := by
  have hBridge1 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge8 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E0LogH2 = N3.frac (153446397286285307713032781027289780325279513883565301203356008171813852831328) (761211049042256193251864046295890117541891470305147948823024130394731510903665) := by simp only [q11EdgeS005G035082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082E0LogH3 = N3.frac (3635483965768003111988362223745463417519082512320959) (25231000041171537285651146893081332647991391531481253) := by simp only [q11EdgeS005G035082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25231000041171537285651146893081332647991391531481253 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (152242209808451238650372809259178023508378294061029589764604826078946302180733 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (66246336893398020981241 : Int) * (3635483965768003111988362223745463417519082512320959 : Int) * (152242209808451238650372809259178023508378294061029589764604826078946302180733 : Int) = (240837495566813812531994353622351363380243964507142287750236418573510130119 : Int) * 6033934824621492054983161 * 25231000041171537285651146893081332647991391531481253 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH3) = N3.frac (240837495566813812531994353622351363380243964507142287750236418573510130119) (152242209808451238650372809259178023508378294061029589764604826078946302180733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (152242209808451238650372809259178023508378294061029589764604826078946302180733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (761211049042256193251864046295890117541891470305147948823024130394731510903665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 152242209808451238650372809259178023508378294061029589764604826078946302180733 + (240837495566813812531994353622351363380243964507142287750236418573510130119 : Int) * 5) * (761211049042256193251864046295890117541891470305147948823024130394731510903665 : Int) = (153446397286285307713032781027289780325279513883565301203356008171813852831328 : Int) * 5 * 152242209808451238650372809259178023508378294061029589764604826078946302180733 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH3)) = N3.frac (153446397286285307713032781027289780325279513883565301203356008171813852831328) (761211049042256193251864046295890117541891470305147948823024130394731510903665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (761211049042256193251864046295890117541891470305147948823024130394731510903665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (761211049042256193251864046295890117541891470305147948823024130394731510903665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (153446397286285307713032781027289780325279513883565301203356008171813852831328 : Int) * 761211049042256193251864046295890117541891470305147948823024130394731510903665 = (153446397286285307713032781027289780325279513883565301203356008171813852831328 : Int) * 761211049042256193251864046295890117541891470305147948823024130394731510903665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH3)) = q11EdgeS005G035082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082E0LogY ^ 2) 2 3 q11EdgeS005G035082E0LogH3 q11EdgeS005G035082E0LogH2 q11EdgeS005G035082E0LogH3_exact hBridge32
theorem q11EdgeS005G035082E0LogH1_exact : hsum (q11EdgeS005G035082E0LogY ^ 2) 1 5 = q11EdgeS005G035082E0LogH1 := by
  have hBridge1 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge8 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E0LogH1 = N3.frac (1541197880963948156061308132037812745343430234111658956692104432131932448189716173851145553926447846403) (4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065) := by simp only [q11EdgeS005G035082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082E0LogH2 = N3.frac (153446397286285307713032781027289780325279513883565301203356008171813852831328) (761211049042256193251864046295890117541891470305147948823024130394731510903665) := by simp only [q11EdgeS005G035082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (761211049042256193251864046295890117541891470305147948823024130394731510903665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (66246336893398020981241 : Int) * (153446397286285307713032781027289780325279513883565301203356008171813852831328 : Int) * (4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 : Int) = (10165261729705452348889524576454360347312910767485856807756072563374100998003274756806625936625118048 : Int) * 6033934824621492054983161 * 761211049042256193251864046295890117541891470305147948823024130394731510903665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH2) = N3.frac (10165261729705452348889524576454360347312910767485856807756072563374100998003274756806625936625118048) (4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 + (10165261729705452348889524576454360347312910767485856807756072563374100998003274756806625936625118048 : Int) * 3) * (4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 : Int) = (1541197880963948156061308132037812745343430234111658956692104432131932448189716173851145553926447846403 : Int) * 3 * 4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH2)) = N3.frac (1541197880963948156061308132037812745343430234111658956692104432131932448189716173851145553926447846403) (4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1541197880963948156061308132037812745343430234111658956692104432131932448189716173851145553926447846403 : Int) * 4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 = (1541197880963948156061308132037812745343430234111658956692104432131932448189716173851145553926447846403 : Int) * 4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH2)) = q11EdgeS005G035082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082E0LogY ^ 2) 1 4 q11EdgeS005G035082E0LogH2 q11EdgeS005G035082E0LogH1 q11EdgeS005G035082E0LogH2_exact hBridge32
theorem q11EdgeS005G035082E0LogH0_exact : hsum (q11EdgeS005G035082E0LogY ^ 2) 0 6 = q11EdgeS005G035082E0LogH0 := by
  have hBridge1 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge8 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E0LogH0 = N3.frac (27816551830528590466143944427588413494375505722194271367992019791521199049188934896309999624254252375843760499025951217119016588) (27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465) := by simp only [q11EdgeS005G035082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082E0LogH1 = N3.frac (1541197880963948156061308132037812745343430234111658956692104432131932448189716173851145553926447846403) (4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065) := by simp only [q11EdgeS005G035082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (66246336893398020981241 : Int) * (1541197880963948156061308132037812745343430234111658956692104432131932448189716173851145553926447846403 : Int) * (27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 : Int) = (102098714041728850226691379037278444207337839291019827979459995932051388915488602473591943825032084074853175498045933312326123 : Int) * 6033934824621492054983161 * 4593097857702728111137255822384075154988351970032519299653045078705675041575138697283016783969468185065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH1) = N3.frac (102098714041728850226691379037278444207337839291019827979459995932051388915488602473591943825032084074853175498045933312326123) (27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 + (102098714041728850226691379037278444207337839291019827979459995932051388915488602473591943825032084074853175498045933312326123 : Int) * 1) * (27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 : Int) = (27816551830528590466143944427588413494375505722194271367992019791521199049188934896309999624254252375843760499025951217119016588 : Int) * 1 * 27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH1)) = N3.frac (27816551830528590466143944427588413494375505722194271367992019791521199049188934896309999624254252375843760499025951217119016588) (27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27816551830528590466143944427588413494375505722194271367992019791521199049188934896309999624254252375843760499025951217119016588 : Int) * 27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 = (27816551830528590466143944427588413494375505722194271367992019791521199049188934896309999624254252375843760499025951217119016588 : Int) * 27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082E0LogY ^ 2) * q11EdgeS005G035082E0LogH1)) = q11EdgeS005G035082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082E0LogY ^ 2) 0 5 q11EdgeS005G035082E0LogH1 q11EdgeS005G035082E0LogH0 q11EdgeS005G035082E0LogH1_exact hBridge32
theorem q11EdgeS005G035082E0LogP0_exact : (q11EdgeS005G035082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082E0LogP0 := by
  have hBridge1 : q11EdgeS005G035082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082E0LogP1_exact : (q11EdgeS005G035082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082E0LogP1 := by
  have hBridge1 : q11EdgeS005G035082E0LogP1 = N3.frac (66246336893398020981241) (6033934824621492054983161) := by simp only [q11EdgeS005G035082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge10 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (66246336893398020981241 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 1 * 6033934824621492054983161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E0LogP0 * (q11EdgeS005G035082E0LogY ^ 2)) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (66246336893398020981241 : Int) * 6033934824621492054983161 = (66246336893398020981241 : Int) * 6033934824621492054983161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082E0LogP0 * (q11EdgeS005G035082E0LogY ^ 2)) = q11EdgeS005G035082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E0LogY ^ 2) 0 q11EdgeS005G035082E0LogP0 q11EdgeS005G035082E0LogP1 q11EdgeS005G035082E0LogP0_exact hBridge19
theorem q11EdgeS005G035082E0LogP2_exact : (q11EdgeS005G035082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082E0LogP2 := by
  have hBridge1 : q11EdgeS005G035082E0LogP2 = N3.frac (4388577151793587757476705859149934048473900081) (36408369467779996083190688157404520415571993551921) := by simp only [q11EdgeS005G035082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E0LogP1 = N3.frac (66246336893398020981241) (6033934824621492054983161) := by simp only [q11EdgeS005G035082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge10 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge9.trans hBridge8
  have hInt11 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (36408369467779996083190688157404520415571993551921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (66246336893398020981241 : Int) * (66246336893398020981241 : Int) * (36408369467779996083190688157404520415571993551921 : Int) = (4388577151793587757476705859149934048473900081 : Int) * 6033934824621492054983161 * 6033934824621492054983161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E0LogP1 * (q11EdgeS005G035082E0LogY ^ 2)) = N3.frac (4388577151793587757476705859149934048473900081) (36408369467779996083190688157404520415571993551921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36408369467779996083190688157404520415571993551921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (36408369467779996083190688157404520415571993551921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4388577151793587757476705859149934048473900081 : Int) * 36408369467779996083190688157404520415571993551921 = (4388577151793587757476705859149934048473900081 : Int) * 36408369467779996083190688157404520415571993551921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082E0LogP1 * (q11EdgeS005G035082E0LogY ^ 2)) = q11EdgeS005G035082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E0LogY ^ 2) 1 q11EdgeS005G035082E0LogP1 q11EdgeS005G035082E0LogP2 q11EdgeS005G035082E0LogP1_exact hBridge19
theorem q11EdgeS005G035082E0LogP3_exact : (q11EdgeS005G035082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082E0LogP3 := by
  have hBridge1 : q11EdgeS005G035082E0LogP3 = N3.frac (290727160480387159563170952747436260774192567971660005701817809380521) (219685728439323576696064659825653713576303454633520331550656314688234202281) := by simp only [q11EdgeS005G035082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E0LogP2 = N3.frac (4388577151793587757476705859149934048473900081) (36408369467779996083190688157404520415571993551921) := by simp only [q11EdgeS005G035082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge10 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge9.trans hBridge8
  have hInt11 : (36408369467779996083190688157404520415571993551921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (219685728439323576696064659825653713576303454633520331550656314688234202281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4388577151793587757476705859149934048473900081 : Int) * (66246336893398020981241 : Int) * (219685728439323576696064659825653713576303454633520331550656314688234202281 : Int) = (290727160480387159563170952747436260774192567971660005701817809380521 : Int) * 36408369467779996083190688157404520415571993551921 * 6033934824621492054983161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E0LogP2 * (q11EdgeS005G035082E0LogY ^ 2)) = N3.frac (290727160480387159563170952747436260774192567971660005701817809380521) (219685728439323576696064659825653713576303454633520331550656314688234202281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219685728439323576696064659825653713576303454633520331550656314688234202281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (219685728439323576696064659825653713576303454633520331550656314688234202281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (290727160480387159563170952747436260774192567971660005701817809380521 : Int) * 219685728439323576696064659825653713576303454633520331550656314688234202281 = (290727160480387159563170952747436260774192567971660005701817809380521 : Int) * 219685728439323576696064659825653713576303454633520331550656314688234202281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082E0LogP2 * (q11EdgeS005G035082E0LogY ^ 2)) = q11EdgeS005G035082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E0LogY ^ 2) 2 q11EdgeS005G035082E0LogP2 q11EdgeS005G035082E0LogP3 q11EdgeS005G035082E0LogP2_exact hBridge19
theorem q11EdgeS005G035082E0LogP4_exact : (q11EdgeS005G035082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082E0LogP4 := by
  have hBridge1 : q11EdgeS005G035082E0LogP4 = N3.frac (19259609417244719001180983025243356612829325283267838498410493207278322977208297062771806561) (1325569367302374635248847279187323277052915431466816536696405506119963936962521990557869201722790241) := by simp only [q11EdgeS005G035082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E0LogP3 = N3.frac (290727160480387159563170952747436260774192567971660005701817809380521) (219685728439323576696064659825653713576303454633520331550656314688234202281) := by simp only [q11EdgeS005G035082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge10 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge9.trans hBridge8
  have hInt11 : (219685728439323576696064659825653713576303454633520331550656314688234202281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1325569367302374635248847279187323277052915431466816536696405506119963936962521990557869201722790241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (290727160480387159563170952747436260774192567971660005701817809380521 : Int) * (66246336893398020981241 : Int) * (1325569367302374635248847279187323277052915431466816536696405506119963936962521990557869201722790241 : Int) = (19259609417244719001180983025243356612829325283267838498410493207278322977208297062771806561 : Int) * 219685728439323576696064659825653713576303454633520331550656314688234202281 * 6033934824621492054983161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E0LogP3 * (q11EdgeS005G035082E0LogY ^ 2)) = N3.frac (19259609417244719001180983025243356612829325283267838498410493207278322977208297062771806561) (1325569367302374635248847279187323277052915431466816536696405506119963936962521990557869201722790241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1325569367302374635248847279187323277052915431466816536696405506119963936962521990557869201722790241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1325569367302374635248847279187323277052915431466816536696405506119963936962521990557869201722790241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19259609417244719001180983025243356612829325283267838498410493207278322977208297062771806561 : Int) * 1325569367302374635248847279187323277052915431466816536696405506119963936962521990557869201722790241 = (19259609417244719001180983025243356612829325283267838498410493207278322977208297062771806561 : Int) * 1325569367302374635248847279187323277052915431466816536696405506119963936962521990557869201722790241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082E0LogP3 * (q11EdgeS005G035082E0LogY ^ 2)) = q11EdgeS005G035082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E0LogY ^ 2) 3 q11EdgeS005G035082E0LogP3 q11EdgeS005G035082E0LogP4 q11EdgeS005G035082E0LogP3_exact hBridge19
theorem q11EdgeS005G035082E0LogP5_exact : (q11EdgeS005G035082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082E0LogP5 := by
  have hBridge1 : q11EdgeS005G035082E0LogP5 = N3.frac (1275878573890054787415924013598661097785167174097098699296123013373802324089375291169580828698004807591679461722201) (7998399167817276079629798859610717186195719446725325119772744529751557766312682913084100340672213648418155071725225190131801) := by simp only [q11EdgeS005G035082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E0LogP4 = N3.frac (19259609417244719001180983025243356612829325283267838498410493207278322977208297062771806561) (1325569367302374635248847279187323277052915431466816536696405506119963936962521990557869201722790241) := by simp only [q11EdgeS005G035082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge10 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge9.trans hBridge8
  have hInt11 : (1325569367302374635248847279187323277052915431466816536696405506119963936962521990557869201722790241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7998399167817276079629798859610717186195719446725325119772744529751557766312682913084100340672213648418155071725225190131801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19259609417244719001180983025243356612829325283267838498410493207278322977208297062771806561 : Int) * (66246336893398020981241 : Int) * (7998399167817276079629798859610717186195719446725325119772744529751557766312682913084100340672213648418155071725225190131801 : Int) = (1275878573890054787415924013598661097785167174097098699296123013373802324089375291169580828698004807591679461722201 : Int) * 1325569367302374635248847279187323277052915431466816536696405506119963936962521990557869201722790241 * 6033934824621492054983161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E0LogP4 * (q11EdgeS005G035082E0LogY ^ 2)) = N3.frac (1275878573890054787415924013598661097785167174097098699296123013373802324089375291169580828698004807591679461722201) (7998399167817276079629798859610717186195719446725325119772744529751557766312682913084100340672213648418155071725225190131801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7998399167817276079629798859610717186195719446725325119772744529751557766312682913084100340672213648418155071725225190131801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7998399167817276079629798859610717186195719446725325119772744529751557766312682913084100340672213648418155071725225190131801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1275878573890054787415924013598661097785167174097098699296123013373802324089375291169580828698004807591679461722201 : Int) * 7998399167817276079629798859610717186195719446725325119772744529751557766312682913084100340672213648418155071725225190131801 = (1275878573890054787415924013598661097785167174097098699296123013373802324089375291169580828698004807591679461722201 : Int) * 7998399167817276079629798859610717186195719446725325119772744529751557766312682913084100340672213648418155071725225190131801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082E0LogP4 * (q11EdgeS005G035082E0LogY ^ 2)) = q11EdgeS005G035082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E0LogY ^ 2) 4 q11EdgeS005G035082E0LogP4 q11EdgeS005G035082E0LogP5 q11EdgeS005G035082E0LogP4_exact hBridge19
theorem q11EdgeS005G035082E0LogP6_exact : (q11EdgeS005G035082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082E0LogP6 := by
  have hBridge1 : q11EdgeS005G035082E0LogP6 = N3.frac (84522281840988789431306886446684152112290634871265450017892417415236320979821207547687239016696165684621083410894401088883310141774231441) (48261819279916223741082804098765185733992878590405562447369169793590704855495202532628310881281418143335549377232921323187764489238021657364425602961) := by simp only [q11EdgeS005G035082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E0LogP5 = N3.frac (1275878573890054787415924013598661097785167174097098699296123013373802324089375291169580828698004807591679461722201) (7998399167817276079629798859610717186195719446725325119772744529751557766312682913084100340672213648418155071725225190131801) := by simp only [q11EdgeS005G035082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge10 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge9.trans hBridge8
  have hInt11 : (7998399167817276079629798859610717186195719446725325119772744529751557766312682913084100340672213648418155071725225190131801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (48261819279916223741082804098765185733992878590405562447369169793590704855495202532628310881281418143335549377232921323187764489238021657364425602961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1275878573890054787415924013598661097785167174097098699296123013373802324089375291169580828698004807591679461722201 : Int) * (66246336893398020981241 : Int) * (48261819279916223741082804098765185733992878590405562447369169793590704855495202532628310881281418143335549377232921323187764489238021657364425602961 : Int) = (84522281840988789431306886446684152112290634871265450017892417415236320979821207547687239016696165684621083410894401088883310141774231441 : Int) * 7998399167817276079629798859610717186195719446725325119772744529751557766312682913084100340672213648418155071725225190131801 * 6033934824621492054983161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E0LogP5 * (q11EdgeS005G035082E0LogY ^ 2)) = N3.frac (84522281840988789431306886446684152112290634871265450017892417415236320979821207547687239016696165684621083410894401088883310141774231441) (48261819279916223741082804098765185733992878590405562447369169793590704855495202532628310881281418143335549377232921323187764489238021657364425602961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48261819279916223741082804098765185733992878590405562447369169793590704855495202532628310881281418143335549377232921323187764489238021657364425602961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (48261819279916223741082804098765185733992878590405562447369169793590704855495202532628310881281418143335549377232921323187764489238021657364425602961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (84522281840988789431306886446684152112290634871265450017892417415236320979821207547687239016696165684621083410894401088883310141774231441 : Int) * 48261819279916223741082804098765185733992878590405562447369169793590704855495202532628310881281418143335549377232921323187764489238021657364425602961 = (84522281840988789431306886446684152112290634871265450017892417415236320979821207547687239016696165684621083410894401088883310141774231441 : Int) * 48261819279916223741082804098765185733992878590405562447369169793590704855495202532628310881281418143335549377232921323187764489238021657364425602961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082E0LogP5 * (q11EdgeS005G035082E0LogY ^ 2)) = q11EdgeS005G035082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E0LogY ^ 2) 5 q11EdgeS005G035082E0LogP5 q11EdgeS005G035082E0LogP6 q11EdgeS005G035082E0LogP5_exact hBridge19
def q11EdgeS005G035082E0LogPositive : QI := ⟨((-2817229860561 : Rat) / 1099511627776), ((-1408614930279 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082E0LogPositive_exact : logPos q11EdgeS005G035082E0LogArgument q11EdgeS005G035082E0LogK = q11EdgeS005G035082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082E0LogArgument q11EdgeS005G035082E0LogK q11EdgeS005G035082E0LogDown q11EdgeS005G035082E0LogUp q11EdgeS005G035082E0LogY q11EdgeS005G035082E0LogH0 q11EdgeS005G035082E0LogP6 q11EdgeS005G035082E0LogPositive
    q11EdgeS005G035082E0LogDown_exact q11EdgeS005G035082E0LogUp_exact q11EdgeS005G035082E0LogY_exact q11EdgeS005G035082E0LogH0_exact q11EdgeS005G035082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E0LogDown = N3.frac (1356895265355) (1099511627776) := by simp only [q11EdgeS005G035082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082E0LogUp = N3.frac (339223816339) (274877906944) := by simp only [q11EdgeS005G035082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082E0LogY = N3.frac (257383637579) (2456406893131) := by simp only [q11EdgeS005G035082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082E0LogH0 = N3.frac (27816551830528590466143944427588413494375505722194271367992019791521199049188934896309999624254252375843760499025951217119016588) (27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465) := by simp only [q11EdgeS005G035082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082E0LogP6 = N3.frac (84522281840988789431306886446684152112290634871265450017892417415236320979821207547687239016696165684621083410894401088883310141774231441) (48261819279916223741082804098765185733992878590405562447369169793590704855495202532628310881281418143335549377232921323187764489238021657364425602961) := by simp only [q11EdgeS005G035082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1356895265355 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2456406893131 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2456406893131 ≤ (257383637579 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G035082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (257383637579 : Int) * (27816551830528590466143944427588413494375505722194271367992019791521199049188934896309999624254252375843760499025951217119016588 : Int) * (68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915 : Int) = (7159525295046239756535707662195932827815938119736090998409234562985087433171964213248878887722682671653770146609771610582694905994681160452 : Int) * 2456406893131 * 27714453116486861615917253048551135050168167882903251540012559795589147660273446293836407680429220291768907323527905283806690465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogH0) = N3.frac (7159525295046239756535707662195932827815938119736090998409234562985087433171964213248878887722682671653770146609771610582694905994681160452) (68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (7159525295046239756535707662195932827815938119736090998409234562985087433171964213248878887722682671653770146609771610582694905994681160452 : Int) * (68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915 : Int) = (14319050590092479513071415324391865655631876239472181996818469125970174866343928426497757775445365343307540293219543221165389811989362320904 : Int) * 1 * 68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogH0)) = N3.frac (14319050590092479513071415324391865655631876239472181996818469125970174866343928426497757775445365343307540293219543221165389811989362320904) (68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (48261819279916223741082804098765185733992878590405562447369169793590704855495202532628310881281418143335549377232921323187764489238021657364425602961 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (118550665554228806785795072582057302362343610713537414356602707077268955870727366765649111787500888925552571278953762173222618117962497864923440101213821364160891 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (257383637579 : Int) * (84522281840988789431306886446684152112290634871265450017892417415236320979821207547687239016696165684621083410894401088883310141774231441 : Int) * (118550665554228806785795072582057302362343610713537414356602707077268955870727366765649111787500888925552571278953762173222618117962497864923440101213821364160891 : Int) = (21754652356711151485989437177520260913552720077221605908509561029415373191707615855672071686716474238529449346571973670101404863352273893251610921339 : Int) * 2456406893131 * 48261819279916223741082804098765185733992878590405562447369169793590704855495202532628310881281418143335549377232921323187764489238021657364425602961 := by decide +kernel
  have hBridge31 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogP6) = N3.frac (21754652356711151485989437177520260913552720077221605908509561029415373191707615855672071686716474238529449346571973670101404863352273893251610921339) (118550665554228806785795072582057302362343610713537414356602707077268955870727366765649111787500888925552571278953762173222618117962497864923440101213821364160891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2456406893131 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (257383637579 : Int) * (257383637579 : Int) * (6033934824621492054983161 : Int) = (66246336893398020981241 : Int) * 2456406893131 * 2456406893131 := by decide +kernel
  have hBridge36 : (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) = N3.frac (66246336893398020981241) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G035082E0LogY ^ 2) = (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogY) := pow_two q11EdgeS005G035082E0LogY
  have hBridge38 : (q11EdgeS005G035082E0LogY ^ 2) = N3.frac (66246336893398020981241) (6033934824621492054983161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6033934824621492054983161 - (66246336893398020981241 : Int) * 1) * (6033934824621492054983161 : Int) = (5967688487728094034001920 : Int) * 1 * 6033934824621492054983161 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G035082E0LogY ^ 2)) = N3.frac (5967688487728094034001920) (6033934824621492054983161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (118550665554228806785795072582057302362343610713537414356602707077268955870727366765649111787500888925552571278953762173222618117962497864923440101213821364160891 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6033934824621492054983161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (117249102385664975016596181007953351164533071754855227209626784432222246332003741457238821466917521603726914655078982210973624437986918171901513401325755847147520 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5967688487728094034001920 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (21754652356711151485989437177520260913552720077221605908509561029415373191707615855672071686716474238529449346571973670101404863352273893251610921339 : Int) * 6033934824621492054983161 * (117249102385664975016596181007953351164533071754855227209626784432222246332003741457238821466917521603726914655078982210973624437986918171901513401325755847147520 : Int) = (21754652356711151485989437177520260913552720077221605908509561029415373191707615855672071686716474238529449346571973670101404863352273893251610921339 : Int) * 118550665554228806785795072582057302362343610713537414356602707077268955870727366765649111787500888925552571278953762173222618117962497864923440101213821364160891 * (5967688487728094034001920 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogP6) / ((1 : Rat) - (q11EdgeS005G035082E0LogY ^ 2))) = N3.frac (21754652356711151485989437177520260913552720077221605908509561029415373191707615855672071686716474238529449346571973670101404863352273893251610921339) (117249102385664975016596181007953351164533071754855227209626784432222246332003741457238821466917521603726914655078982210973624437986918171901513401325755847147520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (117249102385664975016596181007953351164533071754855227209626784432222246332003741457238821466917521603726914655078982210973624437986918171901513401325755847147520 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (58624551192832487508298090503976675582266535877427613604813392216111123166001870728619410733458760801863457327539491105486812218993459085950756700662877923573760 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (21754652356711151485989437177520260913552720077221605908509561029415373191707615855672071686716474238529449346571973670101404863352273893251610921339 : Int) * (58624551192832487508298090503976675582266535877427613604813392216111123166001870728619410733458760801863457327539491105486812218993459085950756700662877923573760 : Int) = (21754652356711151485989437177520260913552720077221605908509561029415373191707615855672071686716474238529449346571973670101404863352273893251610921339 : Int) * 1 * 117249102385664975016596181007953351164533071754855227209626784432222246332003741457238821466917521603726914655078982210973624437986918171901513401325755847147520 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogP6) / ((1 : Rat) - (q11EdgeS005G035082E0LogY ^ 2)))) = N3.frac (21754652356711151485989437177520260913552720077221605908509561029415373191707615855672071686716474238529449346571973670101404863352273893251610921339) (58624551192832487508298090503976675582266535877427613604813392216111123166001870728619410733458760801863457327539491105486812218993459085950756700662877923573760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-4 : Rat) = N3.frac (-4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-4 : Int)
  have hBridge60 : (q11EdgeS005G035082E0LogK : Rat) = (-4 : Rat) := by simp only [q11EdgeS005G035082E0LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G035082E0LogK : Rat) = N3.frac (-4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-4 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G035082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((339223816339 : Int) * 1099511627776 - (1356895265355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G035082E0LogUp - q11EdgeS005G035082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1356895265355 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1356895265355 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1356895265355 : Int) = (1 : Int) * 1099511627776 * (1356895265355 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G035082E0LogUp - q11EdgeS005G035082E0LogDown) / q11EdgeS005G035082E0LogDown) = N3.frac (1) (1356895265355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (58624551192832487508298090503976675582266535877427613604813392216111123166001870728619410733458760801863457327539491105486812218993459085950756700662877923573760 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (214956687707052454197092998514581143801643964883901249884315771459074118275340192671604506022682122940166010200978134053451644802976016648486107902430552386437120 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((14319050590092479513071415324391865655631876239472181996818469125970174866343928426497757775445365343307540293219543221165389811989362320904 : Int) * 58624551192832487508298090503976675582266535877427613604813392216111123166001870728619410733458760801863457327539491105486812218993459085950756700662877923573760 - (21754652356711151485989437177520260913552720077221605908509561029415373191707615855672071686716474238529449346571973670101404863352273893251610921339 : Int) * 68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915) * (214956687707052454197092998514581143801643964883901249884315771459074118275340192671604506022682122940166010200978134053451644802976016648486107902430552386437120 : Int) = (45212504424095397789325740412295396944029538791425383640895220807564399438301347703591420870454833805943927743917090040498813902243837950056001534349937459633469 : Int) * 68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915 * 58624551192832487508298090503976675582266535877427613604813392216111123166001870728619410733458760801863457327539491105486812218993459085950756700662877923573760 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogP6) / ((1 : Rat) - (q11EdgeS005G035082E0LogY ^ 2))))) = N3.frac (45212504424095397789325740412295396944029538791425383640895220807564399438301347703591420870454833805943927743917090040498813902243837950056001534349937459633469) (214956687707052454197092998514581143801643964883901249884315771459074118275340192671604506022682122940166010200978134053451644802976016648486107902430552386437120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G035082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (214956687707052454197092998514581143801643964883901249884315771459074118275340192671604506022682122940166010200978134053451644802976016648486107902430552386437120 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (20499867220597501201352405406435121898807903755560040462905480523974811389478701846275759317653858465210534114930928616852917175576783814285860815280013312000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((45212504424095397789325740412295396944029538791425383640895220807564399438301347703591420870454833805943927743917090040498813902243837950056001534349937459633469 : Int) * 125000000000000000000 + (-346573590279972654709 : Int) * 214956687707052454197092998514581143801643964883901249884315771459074118275340192671604506022682122940166010200978134053451644802976016648486107902430552386437120) * (20499867220597501201352405406435121898807903755560040462905480523974811389478701846275759317653858465210534114930928616852917175576783814285860815280013312000000000000000000000 : Int) = (-52525900238275228233740472572784336578615250349471555930920947962921425624401783617615648999029061236685631798808413251098830804746927589462522074748093108479996999970165811539 : Int) * 214956687707052454197092998514581143801643964883901249884315771459074118275340192671604506022682122940166010200978134053451644802976016648486107902430552386437120 * 125000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogP6) / ((1 : Rat) - (q11EdgeS005G035082E0LogY ^ 2))))) + ((q11EdgeS005G035082E0LogK : Rat) * L2.hi)) = N3.frac (-52525900238275228233740472572784336578615250349471555930920947962921425624401783617615648999029061236685631798808413251098830804746927589462522074748093108479996999970165811539) (20499867220597501201352405406435121898807903755560040462905480523974811389478701846275759317653858465210534114930928616852917175576783814285860815280013312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (58624551192832487508298090503976675582266535877427613604813392216111123166001870728619410733458760801863457327539491105486812218993459085950756700662877923573760 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (128974012624231472518255799108748686280986378930340749930589462875444470965204115602962703613609273764099606120586880432070986881785609989091664741458331431862272 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((14319050590092479513071415324391865655631876239472181996818469125970174866343928426497757775445365343307540293219543221165389811989362320904 : Int) * 58624551192832487508298090503976675582266535877427613604813392216111123166001870728619410733458760801863457327539491105486812218993459085950756700662877923573760 + (21754652356711151485989437177520260913552720077221605908509561029415373191707615855672071686716474238529449346571973670101404863352273893251610921339 : Int) * 68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915) * (128974012624231472518255799108748686280986378930340749930589462875444470965204115602962703613609273764099606120586880432070986881785609989091664741458331431862272 : Int) = (27127502654552959143964973313915591689998812422874862152876907550536081731510236264198366032037857398987909132999783601424205025494748951432350925740269563833973 : Int) * 68077973674694252175536037777771431949567187088316793927660043140201498641912694084540876705057047329452842970813854476376031329922051695915 * 58624551192832487508298090503976675582266535877427613604813392216111123166001870728619410733458760801863457327539491105486812218993459085950756700662877923573760 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogP6) / ((1 : Rat) - (q11EdgeS005G035082E0LogY ^ 2))))) = N3.frac (27127502654552959143964973313915591689998812422874862152876907550536081731510236264198366032037857398987909132999783601424205025494748951432350925740269563833973) (128974012624231472518255799108748686280986378930340749930589462875444470965204115602962703613609273764099606120586880432070986881785609989091664741458331431862272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (128974012624231472518255799108748686280986378930340749930589462875444470965204115602962703613609273764099606120586880432070986881785609989091664741458331431862272 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1356895265355 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (214956687707052454197092998514581143801643964883901249884315771459074118275340192671604506022682122940166010200978134053451644802976016648486107902430552386437120 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((27127502654552959143964973313915591689998812422874862152876907550536081731510236264198366032037857398987909132999783601424205025494748951432350925740269563833973 : Int) * 1356895265355 + (1 : Int) * 128974012624231472518255799108748686280986378930340749930589462875444470965204115602962703613609273764099606120586880432070986881785609989091664741458331431862272) * (214956687707052454197092998514581143801643964883901249884315771459074118275340192671604506022682122940166010200978134053451644802976016648486107902430552386437120 : Int) = (45212504424413349946080785689348493363082437417791519526782470738646610391509308762778026094901129666045641980523759905277951149993497975868803646932984983151299 : Int) * 128974012624231472518255799108748686280986378930340749930589462875444470965204115602962703613609273764099606120586880432070986881785609989091664741458331431862272 * 1356895265355 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogP6) / ((1 : Rat) - (q11EdgeS005G035082E0LogY ^ 2))))) + ((q11EdgeS005G035082E0LogUp - q11EdgeS005G035082E0LogDown) / q11EdgeS005G035082E0LogDown)) = N3.frac (45212504424413349946080785689348493363082437417791519526782470738646610391509308762778026094901129666045641980523759905277951149993497975868803646932984983151299) (214956687707052454197092998514581143801643964883901249884315771459074118275340192671604506022682122940166010200978134053451644802976016648486107902430552386437120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G035082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (214956687707052454197092998514581143801643964883901249884315771459074118275340192671604506022682122940166010200978134053451644802976016648486107902430552386437120 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (20499867220597501201352405406435121898807903755560040462905480523974811389478701846275759317653858465210534114930928616852917175576783814285860815280013312000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((45212504424413349946080785689348493363082437417791519526782470738646610391509308762778026094901129666045641980523759905277951149993497975868803646932984983151299 : Int) * 250000000000000000000 + (-693147180559945309417 : Int) * 214956687707052454197092998514581143801643964883901249884315771459074118275340192671604506022682122940166010200978134053451644802976016648486107902430552386437120) * (20499867220597501201352405406435121898807903755560040462905480523974811389478701846275759317653858465210534114930928616852917175576783814285860815280013312000000000000000000000 : Int) = (-52525900238244905953084147039119508637117326439290085015975934364420428467043115848658234210063105823745784590718832871942737084448773467870323827621041603380531207160705914541 : Int) * 214956687707052454197092998514581143801643964883901249884315771459074118275340192671604506022682122940166010200978134053451644802976016648486107902430552386437120 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogP6) / ((1 : Rat) - (q11EdgeS005G035082E0LogY ^ 2))))) + ((q11EdgeS005G035082E0LogUp - q11EdgeS005G035082E0LogDown) / q11EdgeS005G035082E0LogDown)) + ((q11EdgeS005G035082E0LogK : Rat) * L2.lo)) = N3.frac (-52525900238244905953084147039119508637117326439290085015975934364420428467043115848658234210063105823745784590718832871942737084448773467870323827621041603380531207160705914541) (20499867220597501201352405406435121898807903755560040462905480523974811389478701846275759317653858465210534114930928616852917175576783814285860815280013312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (20499867220597501201352405406435121898807903755560040462905480523974811389478701846275759317653858465210534114930928616852917175576783814285860815280013312000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-2817229860561 : Int) * 20499867220597501201352405406435121898807903755560040462905480523974811389478701846275759317653858465210534114930928616852917175576783814285860815280013312000000000000000000000 ≤ (-52525900238275228233740472572784336578615250349471555930920947962921425624401783617615648999029061236685631798808413251098830804746927589462522074748093108479996999970165811539 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-52525900238275228233740472572784336578615250349471555930920947962921425624401783617615648999029061236685631798808413251098830804746927589462522074748093108479996999970165811539 : Int) * 1099511627776 < ((-2817229860561 : Int)+1) * 20499867220597501201352405406435121898807903755560040462905480523974811389478701846275759317653858465210534114930928616852917175576783814285860815280013312000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogP6) / ((1 : Rat) - (q11EdgeS005G035082E0LogY ^ 2))))) + ((q11EdgeS005G035082E0LogK : Rat) * L2.hi))) = N3.frac (-2817229860561) 1099511627776 := root129_rdn_cert (-2817229860561 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (20499867220597501201352405406435121898807903755560040462905480523974811389478701846275759317653858465210534114930928616852917175576783814285860815280013312000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-2817229860558 : Int)-1) * 20499867220597501201352405406435121898807903755560040462905480523974811389478701846275759317653858465210534114930928616852917175576783814285860815280013312000000000000000000000 < (-52525900238244905953084147039119508637117326439290085015975934364420428467043115848658234210063105823745784590718832871942737084448773467870323827621041603380531207160705914541 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-52525900238244905953084147039119508637117326439290085015975934364420428467043115848658234210063105823745784590718832871942737084448773467870323827621041603380531207160705914541 : Int) * 1099511627776 ≤ (-2817229860558 : Int) * 20499867220597501201352405406435121898807903755560040462905480523974811389478701846275759317653858465210534114930928616852917175576783814285860815280013312000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogP6) / ((1 : Rat) - (q11EdgeS005G035082E0LogY ^ 2))))) + ((q11EdgeS005G035082E0LogUp - q11EdgeS005G035082E0LogDown) / q11EdgeS005G035082E0LogDown)) + ((q11EdgeS005G035082E0LogK : Rat) * L2.lo))) = N3.frac (-2817229860558) 1099511627776 := root129_rup_cert (-2817229860558 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G035082E0LogPositive.lo = N3.frac (-2817229860561) (1099511627776) := by simp only [q11EdgeS005G035082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G035082E0LogPositive.hi = N3.frac (-1408614930279) (549755813888) := by simp only [q11EdgeS005G035082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-2817229860561 : Int) * 1099511627776 = (-2817229860561 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogP6) / ((1 : Rat) - (q11EdgeS005G035082E0LogY ^ 2))))) + ((q11EdgeS005G035082E0LogK : Rat) * L2.hi))) = q11EdgeS005G035082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-2817229860558 : Int) * 549755813888 = (-1408614930279 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082E0LogY * q11EdgeS005G035082E0LogP6) / ((1 : Rat) - (q11EdgeS005G035082E0LogY ^ 2))))) + ((q11EdgeS005G035082E0LogUp - q11EdgeS005G035082E0LogDown) / q11EdgeS005G035082E0LogDown)) + ((q11EdgeS005G035082E0LogK : Rat) * L2.lo))) = q11EdgeS005G035082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G035082E0LogValue : QI := ⟨((-2817229860561 : Rat) / 1099511627776), ((-1408614930279 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082E0LogValue_exact : logI q11EdgeS005G035082E0LogArgument = q11EdgeS005G035082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082E0LogArgument q11EdgeS005G035082E0LogK q11EdgeS005G035082E0LogPositive q11EdgeS005G035082E0LogValue q11EdgeS005G035082E0LogK_exact q11EdgeS005G035082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E0LogArgument = N3.frac (5103288792858056024769272936285326891361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 66164285611861082016257581382184025000000 < (5103288792858056024769272936285326891361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082E0LogPositive.lo = N3.frac (-2817229860561) (1099511627776) := by simp only [q11EdgeS005G035082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082E0LogPositive.hi = N3.frac (-1408614930279) (549755813888) := by simp only [q11EdgeS005G035082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082E0LogValue.lo = N3.frac (-2817229860561) (1099511627776) := by simp only [q11EdgeS005G035082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082E0LogValue.hi = N3.frac (-1408614930279) (549755813888) := by simp only [q11EdgeS005G035082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-2817229860561 : Int) * 1099511627776 = (-2817229860561 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082E0LogPositive.lo = q11EdgeS005G035082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1408614930279 : Int) * 549755813888 = (-1408614930279 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082E0LogPositive.hi = q11EdgeS005G035082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082E0AtanMagnitude : Rat := ((30645698831623649231 : Rat) / 64530070013750000000)
def q11EdgeS005G035082E0AtanReduced : Rat := ((30645698831623649231 : Rat) / 64530070013750000000)
def q11EdgeS005G035082E0AtanRatio : Rat := ((-3238672350502701538 : Rat) / 159705838859123649231)
def q11EdgeS005G035082E0AtanDown : Rat := ((-11148490041 : Rat) / 549755813888)
def q11EdgeS005G035082E0AtanUp : Rat := ((-22296980081 : Rat) / 1099511627776)
def q11EdgeS005G035082E0AtanIndex : Nat := 2
theorem q11EdgeS005G035082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082E0AtanArgument = q11EdgeS005G035082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082E0AtanArgument = N3.frac (-30645698831623649231) (64530070013750000000) := by simp only [q11EdgeS005G035082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-30645698831623649231 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082E0AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G035082E0AtanArgument) = N3.frac (30645698831623649231) (64530070013750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-30645698831623649231) (64530070013750000000))
  have hBridge8 : q11EdgeS005G035082E0AtanMagnitude = N3.frac (30645698831623649231) (64530070013750000000) := by simp only [q11EdgeS005G035082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30645698831623649231 : Int) * 64530070013750000000 = (30645698831623649231 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G035082E0AtanArgument) = q11EdgeS005G035082E0AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G035082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082E0AtanMagnitude = q11EdgeS005G035082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G035082E0AtanMagnitude = N3.frac (30645698831623649231) (64530070013750000000) := by simp only [q11EdgeS005G035082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (30645698831623649231 : Int) * 1 ≤ (1 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G035082E0AtanReduced = N3.frac (30645698831623649231) (64530070013750000000) := by simp only [q11EdgeS005G035082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30645698831623649231 : Int) * 64530070013750000000 = (30645698831623649231 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082E0AtanMagnitude = q11EdgeS005G035082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G035082E0AtanIndex_exact : atIdx q11EdgeS005G035082E0AtanReduced = q11EdgeS005G035082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G035082E0AtanReduced = N3.frac (30645698831623649231) (64530070013750000000) := by simp only [q11EdgeS005G035082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 64530070013750000000 ≤ (30645698831623649231 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 64530070013750000000 ≤ (30645698831623649231 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (30645698831623649231 : Int) * 8 < (5 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G035082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G035082E0AtanIndex]
theorem q11EdgeS005G035082E0AtanRatio_exact : (q11EdgeS005G035082E0AtanReduced - (q11EdgeS005G035082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082E0AtanReduced * ((q11EdgeS005G035082E0AtanIndex : Rat) / 4)) = q11EdgeS005G035082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G035082E0AtanReduced = N3.frac (30645698831623649231) (64530070013750000000) := by simp only [q11EdgeS005G035082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G035082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G035082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G035082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((30645698831623649231 : Int) * 2 - (1 : Int) * 64530070013750000000) * (64530070013750000000 : Int) = (-1619336175251350769 : Int) * 64530070013750000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082E0AtanReduced - ((q11EdgeS005G035082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1619336175251350769) (64530070013750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129060140027500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30645698831623649231 : Int) * (1 : Int) * (129060140027500000000 : Int) = (30645698831623649231 : Int) * 64530070013750000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082E0AtanReduced * ((q11EdgeS005G035082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (30645698831623649231) (129060140027500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129060140027500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (129060140027500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 129060140027500000000 + (30645698831623649231 : Int) * 1) * (129060140027500000000 : Int) = (159705838859123649231 : Int) * 1 * 129060140027500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082E0AtanReduced * ((q11EdgeS005G035082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (159705838859123649231) (129060140027500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (129060140027500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (159705838859123649231 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (159705838859123649231 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1619336175251350769 : Int) * 129060140027500000000 * (159705838859123649231 : Int) = (-3238672350502701538 : Int) * 64530070013750000000 * (159705838859123649231 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082E0AtanReduced - ((q11EdgeS005G035082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082E0AtanReduced * ((q11EdgeS005G035082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3238672350502701538) (159705838859123649231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082E0AtanRatio = N3.frac (-3238672350502701538) (159705838859123649231) := by simp only [q11EdgeS005G035082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (159705838859123649231 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (159705838859123649231 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-3238672350502701538 : Int) * 159705838859123649231 = (-3238672350502701538 : Int) * 159705838859123649231 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082E0AtanReduced - ((q11EdgeS005G035082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082E0AtanReduced * ((q11EdgeS005G035082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082E0AtanDown_exact : rdn q11EdgeS005G035082E0AtanRatio = q11EdgeS005G035082E0AtanDown := by
  have hBridge1 : q11EdgeS005G035082E0AtanRatio = N3.frac (-3238672350502701538) (159705838859123649231) := by simp only [q11EdgeS005G035082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (159705838859123649231 : Nat) := by decide +kernel
  have hInt3 : (-22296980082 : Int) * 159705838859123649231 ≤ (-3238672350502701538 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3238672350502701538 : Int) * 1099511627776 < ((-22296980082 : Int)+1) * 159705838859123649231 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082E0AtanRatio) = N3.frac (-22296980082) 1099511627776 := root129_rdn_cert (-22296980082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-22296980082 : Int) * 549755813888 = (-11148490041 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082E0AtanRatio) = q11EdgeS005G035082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082E0AtanUp_exact : rup q11EdgeS005G035082E0AtanRatio = q11EdgeS005G035082E0AtanUp := by
  have hBridge1 : q11EdgeS005G035082E0AtanRatio = N3.frac (-3238672350502701538) (159705838859123649231) := by simp only [q11EdgeS005G035082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (159705838859123649231 : Nat) := by decide +kernel
  have hInt3 : ((-22296980081 : Int)-1) * 159705838859123649231 < (-3238672350502701538 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3238672350502701538 : Int) * 1099511627776 ≤ (-22296980081 : Int) * 159705838859123649231 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082E0AtanRatio) = N3.frac (-22296980081) 1099511627776 := root129_rup_cert (-22296980081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082E0AtanUp = N3.frac (-22296980081) (1099511627776) := by simp only [q11EdgeS005G035082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-22296980081 : Int) * 1099511627776 = (-22296980081 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082E0AtanRatio) = q11EdgeS005G035082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082E0AtanH0 : Rat := ((970732380166093196828277326339992807366526796301303374432522380139742323164613826274428836224441160465815966379188092813 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G035082E0AtanH1 : Rat := ((3211531869568558476799904874102197511307669510023865729145629849241785715851181241520079956770601 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G035082E0AtanH2 : Rat := ((2125113658334179884186754403374433652761323111084835833225476062705725613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G035082E0AtanH3 : Rat := ((1004461102961622544034010239236627481671049227431 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G035082E0AtanH4 : Rat := ((3323427404468481744806855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G035082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082E0AtanP1 : Rat := ((124288830194276181681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G035082E0AtanP2 : Rat := ((15447713311061618673741081228548919985761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G035082E0AtanP3 : Rat := ((1919978216608397400641239805276972423504800012780035969044241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G035082E0AtanP4 : Rat := ((238631846540750317934116330184528378770754250046861120008850321939783856442749121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G035082E0AtanP5 : Rat := ((29659273053649888311582655899555613050332303525219249909896489873633615443266039068760780606499052401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G035082E0AtanP6 : Rat := ((3686316352250762168174557111834755060149105884484069261867371908354363258707688380075407325608271083664572103611015266081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G035082E0AtanH6_exact : hsum (-q11EdgeS005G035082E0AtanDown ^ 2) 6 0 = q11EdgeS005G035082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge8 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (-124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082E0AtanH5_exact : hsum (-q11EdgeS005G035082E0AtanDown ^ 2) 5 1 = q11EdgeS005G035082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge8 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (-124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-124288830194276181681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH6)) = q11EdgeS005G035082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082E0AtanDown ^ 2) 5 0 q11EdgeS005G035082E0AtanH6 q11EdgeS005G035082E0AtanH5 q11EdgeS005G035082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_781abaa5367a9852 : q11EdgeS005G035082E0AtanH4 = N3.frac (3323427404468481744806855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanH4_exact : hsum (-q11EdgeS005G035082E0AtanDown ^ 2) 4 2 = q11EdgeS005G035082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge8 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (-124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E0AtanH4 = N3.frac (3323427404468481744806855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_781abaa5367a9852
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-124288830194276181681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-124288830194276181681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH5) = N3.frac (-124288830194276181681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-124288830194276181681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323427404468481744806855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH5)) = N3.frac (3323427404468481744806855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323427404468481744806855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323427404468481744806855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH5)) = q11EdgeS005G035082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082E0AtanDown ^ 2) 4 1 q11EdgeS005G035082E0AtanH5 q11EdgeS005G035082E0AtanH4 q11EdgeS005G035082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6be5c651b794e191 : q11EdgeS005G035082E0AtanH3 = N3.frac (1004461102961622544034010239236627481671049227431) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanH3_exact : hsum (-q11EdgeS005G035082E0AtanDown ^ 2) 3 3 = q11EdgeS005G035082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge8 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (-124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E0AtanH3 = N3.frac (1004461102961622544034010239236627481671049227431) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6be5c651b794e191
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082E0AtanH4 = N3.frac (3323427404468481744806855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_781abaa5367a9852
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-124288830194276181681 : Int) * (3323427404468481744806855 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-45896100481887461574726179402442048914913695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH4) = N3.frac (-45896100481887461574726179402442048914913695) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-45896100481887461574726179402442048914913695 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004461102961622544034010239236627481671049227431 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH4)) = N3.frac (1004461102961622544034010239236627481671049227431) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004461102961622544034010239236627481671049227431 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004461102961622544034010239236627481671049227431 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH4)) = q11EdgeS005G035082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082E0AtanDown ^ 2) 3 2 q11EdgeS005G035082E0AtanH4 q11EdgeS005G035082E0AtanH3 q11EdgeS005G035082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4c4c81b9ba4d6f37 : q11EdgeS005G035082E0AtanH2 = N3.frac (2125113658334179884186754403374433652761323111084835833225476062705725613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanH2_exact : hsum (-q11EdgeS005G035082E0AtanDown ^ 2) 2 4 = q11EdgeS005G035082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge8 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (-124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E0AtanH2 = N3.frac (2125113658334179884186754403374433652761323111084835833225476062705725613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4c4c81b9ba4d6f37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082E0AtanH3 = N3.frac (1004461102961622544034010239236627481671049227431) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6be5c651b794e191
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-124288830194276181681 : Int) * (1004461102961622544034010239236627481671049227431 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-124843295462752468630080441378037318723690468728645152916279644891511 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH3) = N3.frac (-124843295462752468630080441378037318723690468728645152916279644891511) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-124843295462752468630080441378037318723690468728645152916279644891511 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125113658334179884186754403374433652761323111084835833225476062705725613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH3)) = N3.frac (2125113658334179884186754403374433652761323111084835833225476062705725613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125113658334179884186754403374433652761323111084835833225476062705725613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125113658334179884186754403374433652761323111084835833225476062705725613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH3)) = q11EdgeS005G035082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082E0AtanDown ^ 2) 2 3 q11EdgeS005G035082E0AtanH3 q11EdgeS005G035082E0AtanH2 q11EdgeS005G035082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_412bd98708e8e904 : q11EdgeS005G035082E0AtanH1 = N3.frac (3211531869568558476799904874102197511307669510023865729145629849241785715851181241520079956770601) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanH1_exact : hsum (-q11EdgeS005G035082E0AtanDown ^ 2) 1 5 = q11EdgeS005G035082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge8 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (-124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E0AtanH1 = N3.frac (3211531869568558476799904874102197511307669510023865729145629849241785715851181241520079956770601) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_412bd98708e8e904
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082E0AtanH2 = N3.frac (2125113658334179884186754403374433652761323111084835833225476062705725613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4c4c81b9ba4d6f37
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-124288830194276181681 : Int) * (2125113658334179884186754403374433652761323111084835833225476062705725613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-264127890624233933994412897285157848018029350523033552512731257366472874536736887630123095453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH2) = N3.frac (-264127890624233933994412897285157848018029350523033552512731257366472874536736887630123095453) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-264127890624233933994412897285157848018029350523033552512731257366472874536736887630123095453 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211531869568558476799904874102197511307669510023865729145629849241785715851181241520079956770601 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH2)) = N3.frac (3211531869568558476799904874102197511307669510023865729145629849241785715851181241520079956770601) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211531869568558476799904874102197511307669510023865729145629849241785715851181241520079956770601 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211531869568558476799904874102197511307669510023865729145629849241785715851181241520079956770601 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH2)) = q11EdgeS005G035082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082E0AtanDown ^ 2) 1 4 q11EdgeS005G035082E0AtanH2 q11EdgeS005G035082E0AtanH1 q11EdgeS005G035082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bec9c2bc716d42ca : q11EdgeS005G035082E0AtanH0 = N3.frac (970732380166093196828277326339992807366526796301303374432522380139742323164613826274428836224441160465815966379188092813) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanH0_exact : hsum (-q11EdgeS005G035082E0AtanDown ^ 2) 0 6 = q11EdgeS005G035082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge8 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (-124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E0AtanH0 = N3.frac (970732380166093196828277326339992807366526796301303374432522380139742323164613826274428836224441160465815966379188092813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bec9c2bc716d42ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082E0AtanH1 = N3.frac (3211531869568558476799904874102197511307669510023865729145629849241785715851181241520079956770601) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_412bd98708e8e904
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-124288830194276181681 : Int) * (3211531869568558476799904874102197511307669510023865729145629849241785715851181241520079956770601 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-133052513066770962278221727545836790637979322965231465723569340872261285077443190818684295923160923659347301971853427 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH1) = N3.frac (-133052513066770962278221727545836790637979322965231465723569340872261285077443190818684295923160923659347301971853427) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-133052513066770962278221727545836790637979322965231465723569340872261285077443190818684295923160923659347301971853427 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970732380166093196828277326339992807366526796301303374432522380139742323164613826274428836224441160465815966379188092813 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH1)) = N3.frac (970732380166093196828277326339992807366526796301303374432522380139742323164613826274428836224441160465815966379188092813) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970732380166093196828277326339992807366526796301303374432522380139742323164613826274428836224441160465815966379188092813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970732380166093196828277326339992807366526796301303374432522380139742323164613826274428836224441160465815966379188092813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082E0AtanDown ^ 2)) * q11EdgeS005G035082E0AtanH1)) = q11EdgeS005G035082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082E0AtanDown ^ 2) 0 5 q11EdgeS005G035082E0AtanH1 q11EdgeS005G035082E0AtanH0 q11EdgeS005G035082E0AtanH1_exact hBridge33
theorem q11EdgeS005G035082E0AtanP0_exact : (q11EdgeS005G035082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G035082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3128e14408e76803 : q11EdgeS005G035082E0AtanP1 = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanP1_exact : (q11EdgeS005G035082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G035082E0AtanP1 = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3128e14408e76803
  have hBridge2 : q11EdgeS005G035082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge10 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (124288830194276181681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082E0AtanP0 * (q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124288830194276181681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (124288830194276181681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082E0AtanP0 * (q11EdgeS005G035082E0AtanDown ^ 2)) = q11EdgeS005G035082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E0AtanDown ^ 2) 0 q11EdgeS005G035082E0AtanP0 q11EdgeS005G035082E0AtanP1 q11EdgeS005G035082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7318a9565d7efc55 : q11EdgeS005G035082E0AtanP2 = N3.frac (15447713311061618673741081228548919985761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanP2_exact : (q11EdgeS005G035082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G035082E0AtanP2 = N3.frac (15447713311061618673741081228548919985761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7318a9565d7efc55
  have hBridge2 : q11EdgeS005G035082E0AtanP1 = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3128e14408e76803
  have hBridge3 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge10 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124288830194276181681 : Int) * (124288830194276181681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (15447713311061618673741081228548919985761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082E0AtanP1 * (q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (15447713311061618673741081228548919985761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15447713311061618673741081228548919985761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (15447713311061618673741081228548919985761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082E0AtanP1 * (q11EdgeS005G035082E0AtanDown ^ 2)) = q11EdgeS005G035082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E0AtanDown ^ 2) 1 q11EdgeS005G035082E0AtanP1 q11EdgeS005G035082E0AtanP2 q11EdgeS005G035082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6823bac0e8410579 : q11EdgeS005G035082E0AtanP3 = N3.frac (1919978216608397400641239805276972423504800012780035969044241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanP3_exact : (q11EdgeS005G035082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G035082E0AtanP3 = N3.frac (1919978216608397400641239805276972423504800012780035969044241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6823bac0e8410579
  have hBridge2 : q11EdgeS005G035082E0AtanP2 = N3.frac (15447713311061618673741081228548919985761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7318a9565d7efc55
  have hBridge3 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge10 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15447713311061618673741081228548919985761 : Int) * (124288830194276181681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1919978216608397400641239805276972423504800012780035969044241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082E0AtanP2 * (q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (1919978216608397400641239805276972423504800012780035969044241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1919978216608397400641239805276972423504800012780035969044241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1919978216608397400641239805276972423504800012780035969044241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082E0AtanP2 * (q11EdgeS005G035082E0AtanDown ^ 2)) = q11EdgeS005G035082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E0AtanDown ^ 2) 2 q11EdgeS005G035082E0AtanP2 q11EdgeS005G035082E0AtanP3 q11EdgeS005G035082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_150242fd1c04bc2f : q11EdgeS005G035082E0AtanP4 = N3.frac (238631846540750317934116330184528378770754250046861120008850321939783856442749121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanP4_exact : (q11EdgeS005G035082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G035082E0AtanP4 = N3.frac (238631846540750317934116330184528378770754250046861120008850321939783856442749121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_150242fd1c04bc2f
  have hBridge2 : q11EdgeS005G035082E0AtanP3 = N3.frac (1919978216608397400641239805276972423504800012780035969044241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6823bac0e8410579
  have hBridge3 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge10 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1919978216608397400641239805276972423504800012780035969044241 : Int) * (124288830194276181681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (238631846540750317934116330184528378770754250046861120008850321939783856442749121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082E0AtanP3 * (q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (238631846540750317934116330184528378770754250046861120008850321939783856442749121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238631846540750317934116330184528378770754250046861120008850321939783856442749121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (238631846540750317934116330184528378770754250046861120008850321939783856442749121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082E0AtanP3 * (q11EdgeS005G035082E0AtanDown ^ 2)) = q11EdgeS005G035082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E0AtanDown ^ 2) 3 q11EdgeS005G035082E0AtanP3 q11EdgeS005G035082E0AtanP4 q11EdgeS005G035082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9e77f2d48492b48b : q11EdgeS005G035082E0AtanP5 = N3.frac (29659273053649888311582655899555613050332303525219249909896489873633615443266039068760780606499052401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanP5_exact : (q11EdgeS005G035082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G035082E0AtanP5 = N3.frac (29659273053649888311582655899555613050332303525219249909896489873633615443266039068760780606499052401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9e77f2d48492b48b
  have hBridge2 : q11EdgeS005G035082E0AtanP4 = N3.frac (238631846540750317934116330184528378770754250046861120008850321939783856442749121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_150242fd1c04bc2f
  have hBridge3 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge10 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238631846540750317934116330184528378770754250046861120008850321939783856442749121 : Int) * (124288830194276181681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (29659273053649888311582655899555613050332303525219249909896489873633615443266039068760780606499052401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082E0AtanP4 * (q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (29659273053649888311582655899555613050332303525219249909896489873633615443266039068760780606499052401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29659273053649888311582655899555613050332303525219249909896489873633615443266039068760780606499052401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (29659273053649888311582655899555613050332303525219249909896489873633615443266039068760780606499052401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082E0AtanP4 * (q11EdgeS005G035082E0AtanDown ^ 2)) = q11EdgeS005G035082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E0AtanDown ^ 2) 4 q11EdgeS005G035082E0AtanP4 q11EdgeS005G035082E0AtanP5 q11EdgeS005G035082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ec30da170897d8b : q11EdgeS005G035082E0AtanP6 = N3.frac (3686316352250762168174557111834755060149105884484069261867371908354363258707688380075407325608271083664572103611015266081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanP6_exact : (q11EdgeS005G035082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G035082E0AtanP6 = N3.frac (3686316352250762168174557111834755060149105884484069261867371908354363258707688380075407325608271083664572103611015266081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9ec30da170897d8b
  have hBridge2 : q11EdgeS005G035082E0AtanP5 = N3.frac (29659273053649888311582655899555613050332303525219249909896489873633615443266039068760780606499052401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9e77f2d48492b48b
  have hBridge3 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11148490041 : Int) * (-11148490041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (124288830194276181681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E0AtanDown ^ 2) = (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanDown) := pow_two q11EdgeS005G035082E0AtanDown
  have hBridge10 : (q11EdgeS005G035082E0AtanDown ^ 2) = N3.frac (124288830194276181681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29659273053649888311582655899555613050332303525219249909896489873633615443266039068760780606499052401 : Int) * (124288830194276181681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3686316352250762168174557111834755060149105884484069261867371908354363258707688380075407325608271083664572103611015266081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082E0AtanP5 * (q11EdgeS005G035082E0AtanDown ^ 2)) = N3.frac (3686316352250762168174557111834755060149105884484069261867371908354363258707688380075407325608271083664572103611015266081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3686316352250762168174557111834755060149105884484069261867371908354363258707688380075407325608271083664572103611015266081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3686316352250762168174557111834755060149105884484069261867371908354363258707688380075407325608271083664572103611015266081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082E0AtanP5 * (q11EdgeS005G035082E0AtanDown ^ 2)) = q11EdgeS005G035082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E0AtanDown ^ 2) 5 q11EdgeS005G035082E0AtanP5 q11EdgeS005G035082E0AtanP6 q11EdgeS005G035082E0AtanP5_exact hBridge19
def q11EdgeS005G035082E0AtanSeries : QI := ⟨((-3270809333694381731857826669461150170880604428076390257799523336976762383756485363992139751376804861506635136160435152590406933451550659034311039231315197 : Rat) / (385 * 2 ^ 507)), ((-3270809333547668695738246839771351387324671595590396431223481171634071050125606228191337496664300578007686592487988856754588759220748730158165098885165827 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS005G035082E0AtanShifted : QI := ⟨((6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067 : Rat) / (36716461181640625 * 2 ^ 507)), ((1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS005G035082E0AtanPositive : QI := ⟨((6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067 : Rat) / (36716461181640625 * 2 ^ 507)), ((1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS005G035082E0AtanValue : QI := ⟨((-243746006451 : Rat) / 549755813888), ((-121873003225 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_12c1a5a66823f590 : q11EdgeS005G035082E0AtanSeries.lo = N3.frac (-3270809333694381731857826669461150170880604428076390257799523336976762383756485363992139751376804861506635136160435152590406933451550659034311039231315197) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cde1631a111d4de : q11EdgeS005G035082E0AtanSeries.hi = N3.frac (-3270809333547668695738246839771351387324671595590396431223481171634071050125606228191337496664300578007686592487988856754588759220748730158165098885165827) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanSeries_exact : atser q11EdgeS005G035082E0AtanRatio = q11EdgeS005G035082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082E0AtanRatio q11EdgeS005G035082E0AtanDown q11EdgeS005G035082E0AtanUp q11EdgeS005G035082E0AtanH0 q11EdgeS005G035082E0AtanP6 q11EdgeS005G035082E0AtanSeries
    q11EdgeS005G035082E0AtanDown_exact q11EdgeS005G035082E0AtanUp_exact q11EdgeS005G035082E0AtanH0_exact q11EdgeS005G035082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E0AtanDown = N3.frac (-11148490041) (549755813888) := by simp only [q11EdgeS005G035082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082E0AtanUp = N3.frac (-22296980081) (1099511627776) := by simp only [q11EdgeS005G035082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082E0AtanH0 = N3.frac (970732380166093196828277326339992807366526796301303374432522380139742323164613826274428836224441160465815966379188092813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bec9c2bc716d42ca
  have hBridge7 : q11EdgeS005G035082E0AtanP6 = N3.frac (3686316352250762168174557111834755060149105884484069261867371908354363258707688380075407325608271083664572103611015266081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9ec30da170897d8b
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-11148490041 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-11148490041 : Int) * (970732380166093196828277326339992807366526796301303374432522380139742323164613826274428836224441160465815966379188092813 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-10822200272757915930717902559887516792937355425324716305180669781497533478106900845831374013611402318243632222117169282391514175333 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanH0) = N3.frac (-10822200272757915930717902559887516792937355425324716305180669781497533478106900845831374013611402318243632222117169282391514175333) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G035082E0AtanDown) = N3.frac (11148490041) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11148490041) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11148490041 : Int) * (3686316352250762168174557111834755060149105884484069261867371908354363258707688380075407325608271083664572103611015266081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (41096861141043069966553617110875490025746662928225142589082616783131783488598970435402101398562254443462759881633823831802993599321 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G035082E0AtanDown) * q11EdgeS005G035082E0AtanP6) = N3.frac (41096861141043069966553617110875490025746662928225142589082616783131783488598970435402101398562254443462759881633823831802993599321) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (41096861141043069966553617110875490025746662928225142589082616783131783488598970435402101398562254443462759881633823831802993599321 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3161297010849466920504124393144268463518974071401934045314047444856291037584536187338623184504788803343289221664140294754076430717 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G035082E0AtanDown) * q11EdgeS005G035082E0AtanP6) / (13 : Rat)) = N3.frac (3161297010849466920504124393144268463518974071401934045314047444856291037584536187338623184504788803343289221664140294754076430717) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-10822200272757915930717902559887516792937355425324716305180669781497533478106900845831374013611402318243632222117169282391514175333 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (3161297010849466920504124393144268463518974071401934045314047444856291037584536187338623184504788803343289221664140294754076430717 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-3270809333694381731857826669461150170880604428076390257799523336976762383756485363992139751376804861506635136160435152590406933451550659034311039231315197 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanH0) - (((-q11EdgeS005G035082E0AtanDown) * q11EdgeS005G035082E0AtanP6) / (13 : Rat))) = N3.frac (-3270809333694381731857826669461150170880604428076390257799523336976762383756485363992139751376804861506635136160435152590406933451550659034311039231315197) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-10822200272757915930717902559887516792937355425324716305180669781497533478106900845831374013611402318243632222117169282391514175333 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (3161297010849466920504124393144268463518974071401934045314047444856291037584536187338623184504788803343289221664140294754076430717 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-3270809333694381731855392470762796081351816252293669171082613726941782894541593547459600407277864768642384396308366465211832600750869271007350400379663107 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanH0) + (((-q11EdgeS005G035082E0AtanDown) * q11EdgeS005G035082E0AtanP6) / (13 : Rat))) = N3.frac (-3270809333694381731855392470762796081351816252293669171082613726941782894541593547459600407277864768642384396308366465211832600750869271007350400379663107) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-22296980081 : Int) * 549755813888 - (-11148490041 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G035082E0AtanUp - q11EdgeS005G035082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-3270809333694381731855392470762796081351816252293669171082613726941782894541593547459600407277864768642384396308366465211832600750869271007350400379663107 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-3270809333547668695738246839771351387324671595590396431223481171634071050125606228191337496664300578007686592487988856754588759220748730158165098885165827 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanH0) + (((-q11EdgeS005G035082E0AtanDown) * q11EdgeS005G035082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G035082E0AtanUp - q11EdgeS005G035082E0AtanDown)) = N3.frac (-3270809333547668695738246839771351387324671595590396431223481171634071050125606228191337496664300578007686592487988856754588759220748730158165098885165827) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G035082E0AtanSeries.lo = N3.frac (-3270809333694381731857826669461150170880604428076390257799523336976762383756485363992139751376804861506635136160435152590406933451550659034311039231315197) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12c1a5a66823f590
  have hBridge53 : q11EdgeS005G035082E0AtanSeries.hi = N3.frac (-3270809333547668695738246839771351387324671595590396431223481171634071050125606228191337496664300578007686592487988856754588759220748730158165098885165827) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5cde1631a111d4de
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-3270809333694381731857826669461150170880604428076390257799523336976762383756485363992139751376804861506635136160435152590406933451550659034311039231315197 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-3270809333694381731857826669461150170880604428076390257799523336976762383756485363992139751376804861506635136160435152590406933451550659034311039231315197 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanH0) - (((-q11EdgeS005G035082E0AtanDown) * q11EdgeS005G035082E0AtanP6) / (13 : Rat))) = q11EdgeS005G035082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-3270809333547668695738246839771351387324671595590396431223481171634071050125606228191337496664300578007686592487988856754588759220748730158165098885165827 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-3270809333547668695738246839771351387324671595590396431223481171634071050125606228191337496664300578007686592487988856754588759220748730158165098885165827 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G035082E0AtanDown * q11EdgeS005G035082E0AtanH0) + (((-q11EdgeS005G035082E0AtanDown) * q11EdgeS005G035082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G035082E0AtanUp - q11EdgeS005G035082E0AtanDown)) = q11EdgeS005G035082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_59c5271edf96043f : q11EdgeS005G035082E0AtanShifted.lo = N3.frac (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40e018b28d174df5 : q11EdgeS005G035082E0AtanShifted.hi = N3.frac (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanShifted_exact : atanS q11EdgeS005G035082E0AtanReduced = q11EdgeS005G035082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082E0AtanReduced q11EdgeS005G035082E0AtanRatio q11EdgeS005G035082E0AtanIndex q11EdgeS005G035082E0AtanSeries q11EdgeS005G035082E0AtanShifted
    q11EdgeS005G035082E0AtanIndex_exact q11EdgeS005G035082E0AtanRatio_exact q11EdgeS005G035082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082E0AtanSeries.lo = N3.frac (-3270809333694381731857826669461150170880604428076390257799523336976762383756485363992139751376804861506635136160435152590406933451550659034311039231315197) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12c1a5a66823f590
  have hBridge9 : q11EdgeS005G035082E0AtanSeries.hi = N3.frac (-3270809333547668695738246839771351387324671595590396431223481171634071050125606228191337496664300578007686592487988856754588759220748730158165098885165827) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5cde1631a111d4de
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((463647609000806116214 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-3270809333694381731857826669461150170880604428076390257799523336976762383756485363992139751376804861506635136160435152590406933451550659034311039231315197 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G035082E0AtanSeries.lo) = N3.frac (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : ((463647609000806116215 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-3270809333547668695738246839771351387324671595590396431223481171634071050125606228191337496664300578007686592487988856754588759220748730158165098885165827 : Int) * 1000000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G035082E0AtanSeries.hi) = N3.frac (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G035082E0AtanShifted.lo = N3.frac (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59c5271edf96043f
  have hBridge21 : q11EdgeS005G035082E0AtanShifted.hi = N3.frac (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40e018b28d174df5
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G035082E0AtanSeries.lo) = q11EdgeS005G035082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt27 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt28 : (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G035082E0AtanSeries.hi) = q11EdgeS005G035082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G035082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ae469923a3e2080d : q11EdgeS005G035082E0AtanPositive.lo = N3.frac (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6292b79295d28de5 : q11EdgeS005G035082E0AtanPositive.hi = N3.frac (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E0AtanPositive_exact : atanP q11EdgeS005G035082E0AtanMagnitude = q11EdgeS005G035082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082E0AtanMagnitude q11EdgeS005G035082E0AtanReduced q11EdgeS005G035082E0AtanShifted q11EdgeS005G035082E0AtanPositive
    q11EdgeS005G035082E0AtanReduced_exact q11EdgeS005G035082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E0AtanMagnitude = N3.frac (30645698831623649231) (64530070013750000000) := by simp only [q11EdgeS005G035082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (30645698831623649231 : Int) * 1 ≤ (1 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G035082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082E0AtanShifted.lo = N3.frac (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59c5271edf96043f
  have hBridge10 : q11EdgeS005G035082E0AtanShifted.hi = N3.frac (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40e018b28d174df5
  have hBridge11 : q11EdgeS005G035082E0AtanPositive.lo = N3.frac (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae469923a3e2080d
  have hBridge12 : q11EdgeS005G035082E0AtanPositive.hi = N3.frac (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6292b79295d28de5
  have hInt13 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt14 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt15 : (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G035082E0AtanShifted.lo = q11EdgeS005G035082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt19 : (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G035082E0AtanShifted.hi = q11EdgeS005G035082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G035082E0AtanValue_exact : atanI q11EdgeS005G035082E0AtanArgument = q11EdgeS005G035082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082E0AtanArgument q11EdgeS005G035082E0AtanMagnitude q11EdgeS005G035082E0AtanPositive q11EdgeS005G035082E0AtanValue
    q11EdgeS005G035082E0AtanMagnitude_exact q11EdgeS005G035082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E0AtanArgument = N3.frac (-30645698831623649231) (64530070013750000000) := by simp only [q11EdgeS005G035082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-30645698831623649231 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G035082E0AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082E0AtanPositive.lo = N3.frac (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae469923a3e2080d
  have hBridge10 : q11EdgeS005G035082E0AtanPositive.hi = N3.frac (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6292b79295d28de5
  have hBridge11 : (-q11EdgeS005G035082E0AtanPositive.hi) = N3.frac (-1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329) (((7343292236328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt13 : (-487492012902 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) ≤ (-1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1447053188433182803266729500553405097753524605930588094148813032796283534236859848778762194169363853377395669147783259621749479793267460940327918930115622322766868381696 rfl
  have hInt14 : (-1364163080132334691117861992422671857014102465260497970348161152121934627257668002927479985292291749184679241608244195977364426547716018050954839879889290188876734080329 : Int) * 1099511627776 < ((-487492012902 : Int)+1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1629742182758259139982972729130739613192293723480007472137972066610482851543901146411811501010013833397729754165475107904004045036239073057551678535484377677233131618303 rfl
  have hBridge15 : (rdn (-q11EdgeS005G035082E0AtanPositive.hi)) = N3.frac (-487492012902) 1099511627776 := root129_rdn_cert (-487492012902 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G035082E0AtanPositive.lo) = N3.frac (-6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067) (((36716461181640625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((-487492012900 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (-6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7235265959336019684328003618656288078658430539531850175501034981028815775859875175574656164799264600589079962870570357972324946345633767583935597388760517323141842731007 rfl
  have hInt19 : (-6820815400647681810131003409336362610064582110395807082652320206355933439169903608080261509389226819428454869137577671943457620292690799523775190577126409080973862258067 : Int) * 1099511627776 ≤ (-487492012900 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8148710896621190031920507529764435476070661107521127655932890516005016153043929800378212311097623833286547153695721479656442677801898902405462389939239482676858157268992 rfl
  have hBridge20 : (rup (-q11EdgeS005G035082E0AtanPositive.lo)) = N3.frac (-487492012900) 1099511627776 := root129_rup_cert (-487492012900 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082E0AtanValue.lo = N3.frac (-243746006451) (549755813888) := by simp only [q11EdgeS005G035082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G035082E0AtanValue.hi = N3.frac (-121873003225) (274877906944) := by simp only [q11EdgeS005G035082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-487492012902 : Int) * 549755813888 = (-243746006451 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G035082E0AtanPositive.hi)) = q11EdgeS005G035082E0AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-487492012900 : Int) * 274877906944 = (-121873003225 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G035082E0AtanPositive.lo)) = q11EdgeS005G035082E0AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G035082E0 : EV := ⟨⟨((176520710691 : Rat) / 1099511627776), ((176520710693 : Rat) / 1099511627776)⟩, ⟨((-2817229860561 : Rat) / 2199023255552), ((-1408614930279 : Rat) / 1099511627776)⟩, ⟨((-243746006451 : Rat) / 549755813888), ((-121873003225 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G035082E0AtU_exact : edge q11EdgeS005G035082E0U q11EdgeS005G035082Y = q11EdgeS005G035082E0 := by
  refine q11Edge082_exact q11EdgeS005G035082E0U q11EdgeS005G035082Y q11EdgeS005G035082E0LogArgument q11EdgeS005G035082E0AtanArgument q11EdgeS005G035082E0LogValue q11EdgeS005G035082E0AtanValue q11EdgeS005G035082E0
    q11EdgeS005G035082E0LogArgument_exact q11EdgeS005G035082E0AtanArgument_exact q11EdgeS005G035082E0LogValue_exact q11EdgeS005G035082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E0U = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (257224193286442405000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-30645698831623649231 : Int) * 1 < (0 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G035082E0U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082E0LogValue.lo = N3.frac (-2817229860561) (1099511627776) := by simp only [q11EdgeS005G035082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082E0LogValue.hi = N3.frac (-1408614930279) (549755813888) := by simp only [q11EdgeS005G035082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-2817229860561 : Int) * (2199023255552 : Int) = (-2817229860561 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.lo) = N3.frac (-2817229860561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1408614930279 : Int) * (1099511627776 : Int) = (-1408614930279 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.hi) = N3.frac (-1408614930279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082E0AtanValue.lo = N3.frac (-243746006451) (549755813888) := by simp only [q11EdgeS005G035082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082E0AtanValue.hi = N3.frac (-121873003225) (274877906944) := by simp only [q11EdgeS005G035082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1408614930279 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2508126558055 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.hi) - (1 : Rat)) = N3.frac (-2508126558055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (56564198292748947950724448256000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-30645698831623649231 : Int) * (-2508126558055 : Int) * (56564198292748947950724448256000 : Int) = (15372658225950071666577335521141 : Int) * 257224193286442405000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.hi) - (1 : Rat))) = N3.frac (15372658225950071666577335521141) (56564198292748947950724448256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (-243746006451 : Int) * (1767631196648404623460139008 : Int) = (-196611835773187364483765625 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082E0AtanValue.lo) = N3.frac (-196611835773187364483765625) (1767631196648404623460139008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (56564198292748947950724448256000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (56564198292748947950724448256000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((15372658225950071666577335521141 : Int) * 1767631196648404623460139008 + (-196611835773187364483765625 : Int) * 56564198292748947950724448256000) * (56564198292748947950724448256000 : Int) = (9081079481208076003096835521141 : Int) * 56564198292748947950724448256000 * 1767631196648404623460139008 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082E0AtanValue.lo)) = N3.frac (9081079481208076003096835521141) (56564198292748947950724448256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-2817229860561 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-5016253116113 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.lo) - (1 : Rat)) = N3.frac (-5016253116113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-30645698831623649231 : Int) * (-5016253116113 : Int) * (565641982927489479507244482560000 : Int) = (153726582259592653762268226159103 : Int) * 257224193286442405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.lo) - (1 : Rat))) = N3.frac (153726582259592653762268226159103) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (883815598324202311730069504 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (-121873003225 : Int) * (883815598324202311730069504 : Int) = (-98305917886190369304296875 : Int) * 51444838657288481 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082E0AtanValue.hi) = N3.frac (-98305917886190369304296875) (883815598324202311730069504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (883815598324202311730069504 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (9272819392253925893561384960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((153726582259592653762268226159103 : Int) * 883815598324202311730069504 + (-98305917886190369304296875 : Int) * 565641982927489479507244482560000) * (9272819392253925893561384960000 : Int) = (1488701554302144547664233215723 : Int) * 565641982927489479507244482560000 * 883815598324202311730069504 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082E0AtanValue.hi)) = N3.frac (1488701554302144547664233215723) (9272819392253925893561384960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (56564198292748947950724448256000 : Nat) := by decide +kernel
  have hInt79 : (176520710691 : Int) * 56564198292748947950724448256000 ≤ (9081079481208076003096835521141 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (9081079481208076003096835521141 : Int) * 1099511627776 < ((176520710691 : Int)+1) * 56564198292748947950724448256000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082E0AtanValue.lo))) = N3.frac (176520710691) 1099511627776 := root129_rdn_cert (176520710691 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (9272819392253925893561384960000 : Nat) := by decide +kernel
  have hInt83 : ((176520710693 : Int)-1) * 9272819392253925893561384960000 < (1488701554302144547664233215723 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1488701554302144547664233215723 : Int) * 1099511627776 ≤ (176520710693 : Int) * 9272819392253925893561384960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082E0AtanValue.hi))) = N3.frac (176520710693) 1099511627776 := root129_rup_cert (176520710693 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082E0.g.lo = N3.frac (176520710691) (1099511627776) := by simp only [q11EdgeS005G035082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (176520710691 : Int) * 1099511627776 = (176520710691 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082E0AtanValue.lo))) = q11EdgeS005G035082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082E0.g.hi = N3.frac (176520710693) (1099511627776) := by simp only [q11EdgeS005G035082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (176520710693 : Int) * 1099511627776 = (176520710693 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082E0AtanValue.hi))) = q11EdgeS005G035082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082E0.l.lo = N3.frac (-2817229860561) (2199023255552) := by simp only [q11EdgeS005G035082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2817229860561 : Int) * 2199023255552 = (-2817229860561 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.lo) = q11EdgeS005G035082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082E0.l.hi = N3.frac (-1408614930279) (1099511627776) := by simp only [q11EdgeS005G035082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1408614930279 : Int) * 1099511627776 = (-1408614930279 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E0LogValue.hi) = q11EdgeS005G035082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082E0.a.lo = N3.frac (-243746006451) (549755813888) := by simp only [q11EdgeS005G035082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-243746006451 : Int) * 549755813888 = (-243746006451 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082E0AtanValue.lo = q11EdgeS005G035082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082E0.a.hi = N3.frac (-121873003225) (274877906944) := by simp only [q11EdgeS005G035082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-121873003225 : Int) * 274877906944 = (-121873003225 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082E0AtanValue.hi = q11EdgeS005G035082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082E0_exact : edge (q11EdgeS005G035082X) q11EdgeS005G035082Y = q11EdgeS005G035082E0 := by
  rw [q11EdgeS005G035082E0U_exact]
  exact q11EdgeS005G035082E0AtU_exact

end Li2Lean.P0.Q11Data
end
