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

def q11EdgeS005G035082F01U : Rat := ((355190591098039958269 : Rat) / 257224193286442405000)
def q11EdgeS005G035082F01LogArgument : Rat := ((130324485940554499373163789875387261476361 : Rat) / 66164285611861082016257581382184025000000)
def q11EdgeS005G035082F01AtanArgument : Rat := ((355190591098039958269 : Rat) / 64530070013750000000)
theorem q11EdgeS005G035082F01U_exact : q11EdgeS005G035082X + frequencyEdge 1 = q11EdgeS005G035082F01U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 2 + (3 : Int) * 257224193286442405000) * (257224193286442405000 : Int) = (355190591098039958269 : Int) * 257224193286442405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X + frequencyEdge 1) = N3.frac (355190591098039958269) (257224193286442405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082F01U = N3.frac (355190591098039958269) (257224193286442405000) := by simp only [q11EdgeS005G035082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (355190591098039958269 : Int) * 257224193286442405000 = (355190591098039958269 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X + frequencyEdge 1) = q11EdgeS005G035082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082F01LogArgument_exact : q11EdgeS005G035082F01U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082F01LogArgument := by
  have hBridge1 : q11EdgeS005G035082F01U = N3.frac (355190591098039958269) (257224193286442405000) := by simp only [q11EdgeS005G035082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (355190591098039958269 : Int) * (355190591098039958269 : Int) * (66164285611861082016257581382184025000000 : Int) = (126160356004575022447974727375387261476361 : Int) * 257224193286442405000 * 257224193286442405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F01U * q11EdgeS005G035082F01U) = N3.frac (126160356004575022447974727375387261476361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01U ^ 2) = (q11EdgeS005G035082F01U * q11EdgeS005G035082F01U) := pow_two q11EdgeS005G035082F01U
  have hBridge8 : (q11EdgeS005G035082F01U ^ 2) = N3.frac (126160356004575022447974727375387261476361) (66164285611861082016257581382184025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((126160356004575022447974727375387261476361 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 66164285611861082016257581382184025000000) * (66164285611861082016257581382184025000000 : Int) = (130324485940554499373163789875387261476361 : Int) * 66164285611861082016257581382184025000000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082F01U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (130324485940554499373163789875387261476361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082F01LogArgument = N3.frac (130324485940554499373163789875387261476361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (130324485940554499373163789875387261476361 : Int) * 66164285611861082016257581382184025000000 = (130324485940554499373163789875387261476361 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082F01U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082F01AtanArgument_exact : q11EdgeS005G035082F01U / q11EdgeS005G035082Y = q11EdgeS005G035082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G035082F01U = N3.frac (355190591098039958269) (257224193286442405000) := by simp only [q11EdgeS005G035082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (355190591098039958269 : Int) * 51444838657288481 * (64530070013750000000 : Int) = (355190591098039958269 : Int) * 257224193286442405000 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F01U / q11EdgeS005G035082Y) = N3.frac (355190591098039958269) (64530070013750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082F01AtanArgument = N3.frac (355190591098039958269) (64530070013750000000) := by simp only [q11EdgeS005G035082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (355190591098039958269 : Int) * 64530070013750000000 = (355190591098039958269 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082F01U / q11EdgeS005G035082Y) = q11EdgeS005G035082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082F01LogK : Int := 1
def q11EdgeS005G035082F01LogDown : Rat := ((33839368161 : Rat) / 34359738368)
def q11EdgeS005G035082F01LogUp : Rat := ((1082859781153 : Rat) / 1099511627776)
def q11EdgeS005G035082F01LogY : Rat := ((-520370207 : Rat) / 68199106529)
theorem q11EdgeS005G035082F01LogK_exact : logRed q11EdgeS005G035082F01LogArgument = q11EdgeS005G035082F01LogK := by
  have hBridge1 : q11EdgeS005G035082F01LogArgument = N3.frac (130324485940554499373163789875387261476361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66164285611861082016257581382184025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-25843118181733210073456080806172914522759 : Int) * 130324485940554499373163789875387261476361 + (50903460393919948487102809675722723751843 : Int) * 66164285611861082016257581382184025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082F01LogArgument.num = (130324485940554499373163789875387261476361 : Int) ∧ q11EdgeS005G035082F01LogArgument.den = (66164285611861082016257581382184025000000 : Nat) := N3.canonical hInt2 (-25843118181733210073456080806172914522759) (50903460393919948487102809675722723751843) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 130324485940554499373163789875387261476361 := by decide +kernel
  have hInt6 : (130324485940554499373163789875387261476361 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 130324485940554499373163789875387261476361 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 66164285611861082016257581382184025000000 := by decide +kernel
  have hInt9 : (66164285611861082016257581382184025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 66164285611861082016257581382184025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (132328571223722164032515162764368050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (130324485940554499373163789875387261476361 : Int) * 1 * (132328571223722164032515162764368050000000 : Int) = (130324485940554499373163789875387261476361 : Int) * 66164285611861082016257581382184025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F01LogArgument / pow2z (1 : Int)) = N3.frac (130324485940554499373163789875387261476361) (132328571223722164032515162764368050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (132328571223722164032515162764368050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (130324485940554499373163789875387261476361 : Int) * 3 ≤ (4 : Int) * 132328571223722164032515162764368050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G035082F01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (132328571223722164032515162764368050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 132328571223722164032515162764368050000000 ≤ (130324485940554499373163789875387261476361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 130324485940554499373163789875387261476361 : Int) - (Nat.log2 66164285611861082016257581382184025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G035082F01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G035082F01LogDown_exact : rdn (q11EdgeS005G035082F01LogArgument / pow2z q11EdgeS005G035082F01LogK) = q11EdgeS005G035082F01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G035082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G035082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F01LogArgument = N3.frac (130324485940554499373163789875387261476361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (132328571223722164032515162764368050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (130324485940554499373163789875387261476361 : Int) * 1 * (132328571223722164032515162764368050000000 : Int) = (130324485940554499373163789875387261476361 : Int) * 66164285611861082016257581382184025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F01LogArgument / pow2z q11EdgeS005G035082F01LogK) = N3.frac (130324485940554499373163789875387261476361) (132328571223722164032515162764368050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132328571223722164032515162764368050000000 : Nat) := by decide +kernel
  have hInt17 : (1082859781152 : Int) * 132328571223722164032515162764368050000000 ≤ (130324485940554499373163789875387261476361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (130324485940554499373163789875387261476361 : Int) * 1099511627776 < ((1082859781152 : Int)+1) * 132328571223722164032515162764368050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G035082F01LogArgument / pow2z q11EdgeS005G035082F01LogK)) = N3.frac (1082859781152) 1099511627776 := root129_rdn_cert (1082859781152 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082F01LogDown = N3.frac (33839368161) (34359738368) := by simp only [q11EdgeS005G035082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1082859781152 : Int) * 34359738368 = (33839368161 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G035082F01LogArgument / pow2z q11EdgeS005G035082F01LogK)) = q11EdgeS005G035082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082F01LogUp_exact : rup (q11EdgeS005G035082F01LogArgument / pow2z q11EdgeS005G035082F01LogK) = q11EdgeS005G035082F01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G035082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G035082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F01LogArgument = N3.frac (130324485940554499373163789875387261476361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (132328571223722164032515162764368050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (130324485940554499373163789875387261476361 : Int) * 1 * (132328571223722164032515162764368050000000 : Int) = (130324485940554499373163789875387261476361 : Int) * 66164285611861082016257581382184025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F01LogArgument / pow2z q11EdgeS005G035082F01LogK) = N3.frac (130324485940554499373163789875387261476361) (132328571223722164032515162764368050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132328571223722164032515162764368050000000 : Nat) := by decide +kernel
  have hInt17 : ((1082859781153 : Int)-1) * 132328571223722164032515162764368050000000 < (130324485940554499373163789875387261476361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (130324485940554499373163789875387261476361 : Int) * 1099511627776 ≤ (1082859781153 : Int) * 132328571223722164032515162764368050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G035082F01LogArgument / pow2z q11EdgeS005G035082F01LogK)) = N3.frac (1082859781153) 1099511627776 := root129_rup_cert (1082859781153 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082F01LogUp = N3.frac (1082859781153) (1099511627776) := by simp only [q11EdgeS005G035082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1082859781153 : Int) * 1099511627776 = (1082859781153 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G035082F01LogArgument / pow2z q11EdgeS005G035082F01LogK)) = q11EdgeS005G035082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082F01LogY_exact : logCoordinate q11EdgeS005G035082F01LogDown = q11EdgeS005G035082F01LogY := by
  have hBridge1 : q11EdgeS005G035082F01LogDown = N3.frac (33839368161) (34359738368) := by simp only [q11EdgeS005G035082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((33839368161 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-520370207 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082F01LogDown - (1 : Rat)) = N3.frac (-520370207) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((33839368161 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (68199106529 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082F01LogDown + (1 : Rat)) = N3.frac (68199106529) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-520370207 : Int) * 34359738368 * (68199106529 : Int) = (-520370207 : Int) * 34359738368 * (68199106529 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082F01LogDown - (1 : Rat)) / (q11EdgeS005G035082F01LogDown + (1 : Rat))) = N3.frac (-520370207) (68199106529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082F01LogDown = ((q11EdgeS005G035082F01LogDown - (1 : Rat)) / (q11EdgeS005G035082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082F01LogDown = N3.frac (-520370207) (68199106529) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-520370207 : Int) * 68199106529 = (-520370207 : Int) * 68199106529 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082F01LogDown = q11EdgeS005G035082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082F01LogH0 : Rat := ((1077458316427050808036456399662944621918204684019984275896888882993390512249875888626721098338291671823153215284 : Rat) / 1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495)
def q11EdgeS005G035082F01LogH1 : Rat := ((77219786312696538906003094994285346758282189244724968964009478106042212926261163156853061 : Rat) / 231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695)
def q11EdgeS005G035082F01LogH2 : Rat := ((9961514363641595117106425796832324718877896583502915059163525311904 : Rat) / 49805500549629157976175711118662714572116158565427864228454598238895)
def q11EdgeS005G035082F01LogH3 : Rat := ((2141754069865873690072012740250200779326148975 : Rat) / 14991599611163571533511400722644823817349447733)
def q11EdgeS005G035082F01LogH4 : Rat := ((51164736511263793711892 : Rat) / 460460695004035152356259)
def q11EdgeS005G035082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082F01LogP1 : Rat := ((270785152333222849 : Rat) / 4651118131353890427841)
def q11EdgeS005G035082F01LogP2 : Rat := ((73324598724126703743713563095676801 : Rat) / 21632899871808905531762483005259486027921281)
def q11EdgeS005G035082F01LogP3 : Rat := ((19855212635285087229135711485783632436341435212426049 : Rat) / 100617172827533652477122648724571140549729613263490634804958784321)
def q11EdgeS005G035082F01LogP4 : Rat := ((5376496778054203430505267157012184337321690855901444145457976249593601 : Rat) / 467982356863709761389085938173551200631966345295824528664727619479345173822729932680961)
def q11EdgeS005G035082F01LogP5 : Rat := ((1455875499064489314190832547450690833199403723907793506448075889722470440676266817389249 : Rat) / 2176641225162527243610999142940580659044312235289181823384896331296873743677520679035471554970953416445035201)
def q11EdgeS005G035082F01LogP6 : Rat := ((394229468792384578333106312372707880916354070144626992609919575428362114635561312499735149205456293750401 : Rat) / 10123815467805776378969697205758710279417656174248813010025210731886793674336444974925110503298152481387753043177743483542195431041)
theorem q11EdgeS005G035082F01LogH6_exact : hsum (q11EdgeS005G035082F01LogY ^ 2) 6 0 = q11EdgeS005G035082F01LogH6 := by
  have hBridge1 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge8 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082F01LogH5_exact : hsum (q11EdgeS005G035082F01LogY ^ 2) 5 1 = q11EdgeS005G035082F01LogH5 := by
  have hBridge1 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge8 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (270785152333222849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4651118131353890427841 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH6)) = q11EdgeS005G035082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F01LogY ^ 2) 5 0 q11EdgeS005G035082F01LogH6 q11EdgeS005G035082F01LogH5 q11EdgeS005G035082F01LogH6_exact hBridge32
theorem q11EdgeS005G035082F01LogH4_exact : hsum (q11EdgeS005G035082F01LogY ^ 2) 4 2 = q11EdgeS005G035082F01LogH4 := by
  have hBridge1 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge8 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F01LogH4 = N3.frac (51164736511263793711892) (460460695004035152356259) := by simp only [q11EdgeS005G035082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51162299444892794706251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (270785152333222849 : Int) * (1 : Int) * (51162299444892794706251 : Int) = (270785152333222849 : Int) * 4651118131353890427841 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH5) = N3.frac (270785152333222849) (51162299444892794706251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51162299444892794706251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (460460695004035152356259 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51162299444892794706251 + (270785152333222849 : Int) * 9) * (460460695004035152356259 : Int) = (51164736511263793711892 : Int) * 9 * 51162299444892794706251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH5)) = N3.frac (51164736511263793711892) (460460695004035152356259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (460460695004035152356259 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (460460695004035152356259 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51164736511263793711892 : Int) * 460460695004035152356259 = (51164736511263793711892 : Int) * 460460695004035152356259 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH5)) = q11EdgeS005G035082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F01LogY ^ 2) 4 1 q11EdgeS005G035082F01LogH5 q11EdgeS005G035082F01LogH4 q11EdgeS005G035082F01LogH5_exact hBridge32
theorem q11EdgeS005G035082F01LogH3_exact : hsum (q11EdgeS005G035082F01LogY ^ 2) 3 3 = q11EdgeS005G035082F01LogH3 := by
  have hBridge1 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge8 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F01LogH3 = N3.frac (2141754069865873690072012740250200779326148975) (14991599611163571533511400722644823817349447733) := by simp only [q11EdgeS005G035082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F01LogH4 = N3.frac (51164736511263793711892) (460460695004035152356259) := by simp only [q11EdgeS005G035082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (460460695004035152356259 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2141657087309081647644485817520689116764206819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (270785152333222849 : Int) * (51164736511263793711892 : Int) * (2141657087309081647644485817520689116764206819 : Int) = (13854650970291775360988961358808937420308 : Int) * 4651118131353890427841 * 460460695004035152356259 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH4) = N3.frac (13854650970291775360988961358808937420308) (2141657087309081647644485817520689116764206819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2141657087309081647644485817520689116764206819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14991599611163571533511400722644823817349447733 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2141657087309081647644485817520689116764206819 + (13854650970291775360988961358808937420308 : Int) * 7) * (14991599611163571533511400722644823817349447733 : Int) = (2141754069865873690072012740250200779326148975 : Int) * 7 * 2141657087309081647644485817520689116764206819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH4)) = N3.frac (2141754069865873690072012740250200779326148975) (14991599611163571533511400722644823817349447733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14991599611163571533511400722644823817349447733 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14991599611163571533511400722644823817349447733 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2141754069865873690072012740250200779326148975 : Int) * 14991599611163571533511400722644823817349447733 = (2141754069865873690072012740250200779326148975 : Int) * 14991599611163571533511400722644823817349447733 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH4)) = q11EdgeS005G035082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F01LogY ^ 2) 3 2 q11EdgeS005G035082F01LogH4 q11EdgeS005G035082F01LogH3 q11EdgeS005G035082F01LogH4_exact hBridge32
theorem q11EdgeS005G035082F01LogH2_exact : hsum (q11EdgeS005G035082F01LogY ^ 2) 2 4 = q11EdgeS005G035082F01LogH2 := by
  have hBridge1 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge8 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F01LogH2 = N3.frac (9961514363641595117106425796832324718877896583502915059163525311904) (49805500549629157976175711118662714572116158565427864228454598238895) := by simp only [q11EdgeS005G035082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F01LogH3 = N3.frac (2141754069865873690072012740250200779326148975) (14991599611163571533511400722644823817349447733) := by simp only [q11EdgeS005G035082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14991599611163571533511400722644823817349447733 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9961100109925831595235142223732542914423231713085572845690919647779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (270785152333222849 : Int) * (2141754069865873690072012740250200779326148975 : Int) * (9961100109925831595235142223732542914423231713085572845690919647779 : Int) = (82850743152704374256714619956360890932974083468442694521132825 : Int) * 4651118131353890427841 * 14991599611163571533511400722644823817349447733 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH3) = N3.frac (82850743152704374256714619956360890932974083468442694521132825) (9961100109925831595235142223732542914423231713085572845690919647779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9961100109925831595235142223732542914423231713085572845690919647779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49805500549629157976175711118662714572116158565427864228454598238895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9961100109925831595235142223732542914423231713085572845690919647779 + (82850743152704374256714619956360890932974083468442694521132825 : Int) * 5) * (49805500549629157976175711118662714572116158565427864228454598238895 : Int) = (9961514363641595117106425796832324718877896583502915059163525311904 : Int) * 5 * 9961100109925831595235142223732542914423231713085572845690919647779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH3)) = N3.frac (9961514363641595117106425796832324718877896583502915059163525311904) (49805500549629157976175711118662714572116158565427864228454598238895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49805500549629157976175711118662714572116158565427864228454598238895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49805500549629157976175711118662714572116158565427864228454598238895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9961514363641595117106425796832324718877896583502915059163525311904 : Int) * 49805500549629157976175711118662714572116158565427864228454598238895 = (9961514363641595117106425796832324718877896583502915059163525311904 : Int) * 49805500549629157976175711118662714572116158565427864228454598238895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH3)) = q11EdgeS005G035082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F01LogY ^ 2) 2 3 q11EdgeS005G035082F01LogH3 q11EdgeS005G035082F01LogH2 q11EdgeS005G035082F01LogH3_exact hBridge32
theorem q11EdgeS005G035082F01LogH1_exact : hsum (q11EdgeS005G035082F01LogY ^ 2) 1 5 = q11EdgeS005G035082F01LogH1 := by
  have hBridge1 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge8 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F01LogH1 = N3.frac (77219786312696538906003094994285346758282189244724968964009478106042212926261163156853061) (231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695) := by simp only [q11EdgeS005G035082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F01LogH2 = N3.frac (9961514363641595117106425796832324718877896583502915059163525311904) (49805500549629157976175711118662714572116158565427864228454598238895) := by simp only [q11EdgeS005G035082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49805500549629157976175711118662714572116158565427864228454598238895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (270785152333222849 : Int) * (9961514363641595117106425796832324718877896583502915059163525311904 : Int) * (231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 : Int) = (2697430184428276803915195649398654007742270913921734329420891950259245510724264494496 : Int) * 4651118131353890427841 * 49805500549629157976175711118662714572116158565427864228454598238895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH2) = N3.frac (2697430184428276803915195649398654007742270913921734329420891950259245510724264494496) (231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 + (2697430184428276803915195649398654007742270913921734329420891950259245510724264494496 : Int) * 3) * (231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 : Int) = (77219786312696538906003094994285346758282189244724968964009478106042212926261163156853061 : Int) * 3 * 231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH2)) = N3.frac (77219786312696538906003094994285346758282189244724968964009478106042212926261163156853061) (231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (77219786312696538906003094994285346758282189244724968964009478106042212926261163156853061 : Int) * 231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 = (77219786312696538906003094994285346758282189244724968964009478106042212926261163156853061 : Int) * 231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH2)) = q11EdgeS005G035082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F01LogY ^ 2) 1 4 q11EdgeS005G035082F01LogH2 q11EdgeS005G035082F01LogH1 q11EdgeS005G035082F01LogH2_exact hBridge32
theorem q11EdgeS005G035082F01LogH0_exact : hsum (q11EdgeS005G035082F01LogY ^ 2) 0 6 = q11EdgeS005G035082F01LogH0 := by
  have hBridge1 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge8 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F01LogH0 = N3.frac (1077458316427050808036456399662944621918204684019984275896888882993390512249875888626721098338291671823153215284) (1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495) := by simp only [q11EdgeS005G035082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F01LogH1 = N3.frac (77219786312696538906003094994285346758282189244724968964009478106042212926261163156853061) (231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695) := by simp only [q11EdgeS005G035082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (270785152333222849 : Int) * (77219786312696538906003094994285346758282189244724968964009478106042212926261163156853061 : Int) * (1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 : Int) = (20909971599822449011823907357195691270127551839273321365199001438009129503152504162678627669730682860790789 : Int) * 4651118131353890427841 * 231651266647536331887597539395907844312823340921433141689040171642275861042251316677075695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH1) = N3.frac (20909971599822449011823907357195691270127551839273321365199001438009129503152504162678627669730682860790789) (1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 + (20909971599822449011823907357195691270127551839273321365199001438009129503152504162678627669730682860790789 : Int) * 1) * (1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 : Int) = (1077458316427050808036456399662944621918204684019984275896888882993390512249875888626721098338291671823153215284 : Int) * 1 * 1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH1)) = N3.frac (1077458316427050808036456399662944621918204684019984275896888882993390512249875888626721098338291671823153215284) (1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1077458316427050808036456399662944621918204684019984275896888882993390512249875888626721098338291671823153215284 : Int) * 1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 = (1077458316427050808036456399662944621918204684019984275896888882993390512249875888626721098338291671823153215284 : Int) * 1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082F01LogY ^ 2) * q11EdgeS005G035082F01LogH1)) = q11EdgeS005G035082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F01LogY ^ 2) 0 5 q11EdgeS005G035082F01LogH1 q11EdgeS005G035082F01LogH0 q11EdgeS005G035082F01LogH1_exact hBridge32
theorem q11EdgeS005G035082F01LogP0_exact : (q11EdgeS005G035082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082F01LogP0 := by
  have hBridge1 : q11EdgeS005G035082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082F01LogP1_exact : (q11EdgeS005G035082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082F01LogP1 := by
  have hBridge1 : q11EdgeS005G035082F01LogP1 = N3.frac (270785152333222849) (4651118131353890427841) := by simp only [q11EdgeS005G035082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge10 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (270785152333222849 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 1 * 4651118131353890427841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F01LogP0 * (q11EdgeS005G035082F01LogY ^ 2)) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (270785152333222849 : Int) * 4651118131353890427841 = (270785152333222849 : Int) * 4651118131353890427841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F01LogP0 * (q11EdgeS005G035082F01LogY ^ 2)) = q11EdgeS005G035082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F01LogY ^ 2) 0 q11EdgeS005G035082F01LogP0 q11EdgeS005G035082F01LogP1 q11EdgeS005G035082F01LogP0_exact hBridge19
theorem q11EdgeS005G035082F01LogP2_exact : (q11EdgeS005G035082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082F01LogP2 := by
  have hBridge1 : q11EdgeS005G035082F01LogP2 = N3.frac (73324598724126703743713563095676801) (21632899871808905531762483005259486027921281) := by simp only [q11EdgeS005G035082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F01LogP1 = N3.frac (270785152333222849) (4651118131353890427841) := by simp only [q11EdgeS005G035082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge10 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge9.trans hBridge8
  have hInt11 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21632899871808905531762483005259486027921281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (270785152333222849 : Int) * (270785152333222849 : Int) * (21632899871808905531762483005259486027921281 : Int) = (73324598724126703743713563095676801 : Int) * 4651118131353890427841 * 4651118131353890427841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F01LogP1 * (q11EdgeS005G035082F01LogY ^ 2)) = N3.frac (73324598724126703743713563095676801) (21632899871808905531762483005259486027921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21632899871808905531762483005259486027921281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21632899871808905531762483005259486027921281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (73324598724126703743713563095676801 : Int) * 21632899871808905531762483005259486027921281 = (73324598724126703743713563095676801 : Int) * 21632899871808905531762483005259486027921281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F01LogP1 * (q11EdgeS005G035082F01LogY ^ 2)) = q11EdgeS005G035082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F01LogY ^ 2) 1 q11EdgeS005G035082F01LogP1 q11EdgeS005G035082F01LogP2 q11EdgeS005G035082F01LogP1_exact hBridge19
theorem q11EdgeS005G035082F01LogP3_exact : (q11EdgeS005G035082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082F01LogP3 := by
  have hBridge1 : q11EdgeS005G035082F01LogP3 = N3.frac (19855212635285087229135711485783632436341435212426049) (100617172827533652477122648724571140549729613263490634804958784321) := by simp only [q11EdgeS005G035082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F01LogP2 = N3.frac (73324598724126703743713563095676801) (21632899871808905531762483005259486027921281) := by simp only [q11EdgeS005G035082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge10 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge9.trans hBridge8
  have hInt11 : (21632899871808905531762483005259486027921281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (100617172827533652477122648724571140549729613263490634804958784321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73324598724126703743713563095676801 : Int) * (270785152333222849 : Int) * (100617172827533652477122648724571140549729613263490634804958784321 : Int) = (19855212635285087229135711485783632436341435212426049 : Int) * 21632899871808905531762483005259486027921281 * 4651118131353890427841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F01LogP2 * (q11EdgeS005G035082F01LogY ^ 2)) = N3.frac (19855212635285087229135711485783632436341435212426049) (100617172827533652477122648724571140549729613263490634804958784321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (100617172827533652477122648724571140549729613263490634804958784321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (100617172827533652477122648724571140549729613263490634804958784321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19855212635285087229135711485783632436341435212426049 : Int) * 100617172827533652477122648724571140549729613263490634804958784321 = (19855212635285087229135711485783632436341435212426049 : Int) * 100617172827533652477122648724571140549729613263490634804958784321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F01LogP2 * (q11EdgeS005G035082F01LogY ^ 2)) = q11EdgeS005G035082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F01LogY ^ 2) 2 q11EdgeS005G035082F01LogP2 q11EdgeS005G035082F01LogP3 q11EdgeS005G035082F01LogP2_exact hBridge19
theorem q11EdgeS005G035082F01LogP4_exact : (q11EdgeS005G035082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082F01LogP4 := by
  have hBridge1 : q11EdgeS005G035082F01LogP4 = N3.frac (5376496778054203430505267157012184337321690855901444145457976249593601) (467982356863709761389085938173551200631966345295824528664727619479345173822729932680961) := by simp only [q11EdgeS005G035082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F01LogP3 = N3.frac (19855212635285087229135711485783632436341435212426049) (100617172827533652477122648724571140549729613263490634804958784321) := by simp only [q11EdgeS005G035082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge10 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge9.trans hBridge8
  have hInt11 : (100617172827533652477122648724571140549729613263490634804958784321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (467982356863709761389085938173551200631966345295824528664727619479345173822729932680961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19855212635285087229135711485783632436341435212426049 : Int) * (270785152333222849 : Int) * (467982356863709761389085938173551200631966345295824528664727619479345173822729932680961 : Int) = (5376496778054203430505267157012184337321690855901444145457976249593601 : Int) * 100617172827533652477122648724571140549729613263490634804958784321 * 4651118131353890427841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F01LogP3 * (q11EdgeS005G035082F01LogY ^ 2)) = N3.frac (5376496778054203430505267157012184337321690855901444145457976249593601) (467982356863709761389085938173551200631966345295824528664727619479345173822729932680961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (467982356863709761389085938173551200631966345295824528664727619479345173822729932680961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (467982356863709761389085938173551200631966345295824528664727619479345173822729932680961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5376496778054203430505267157012184337321690855901444145457976249593601 : Int) * 467982356863709761389085938173551200631966345295824528664727619479345173822729932680961 = (5376496778054203430505267157012184337321690855901444145457976249593601 : Int) * 467982356863709761389085938173551200631966345295824528664727619479345173822729932680961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F01LogP3 * (q11EdgeS005G035082F01LogY ^ 2)) = q11EdgeS005G035082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F01LogY ^ 2) 3 q11EdgeS005G035082F01LogP3 q11EdgeS005G035082F01LogP4 q11EdgeS005G035082F01LogP3_exact hBridge19
theorem q11EdgeS005G035082F01LogP5_exact : (q11EdgeS005G035082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082F01LogP5 := by
  have hBridge1 : q11EdgeS005G035082F01LogP5 = N3.frac (1455875499064489314190832547450690833199403723907793506448075889722470440676266817389249) (2176641225162527243610999142940580659044312235289181823384896331296873743677520679035471554970953416445035201) := by simp only [q11EdgeS005G035082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F01LogP4 = N3.frac (5376496778054203430505267157012184337321690855901444145457976249593601) (467982356863709761389085938173551200631966345295824528664727619479345173822729932680961) := by simp only [q11EdgeS005G035082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge10 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge9.trans hBridge8
  have hInt11 : (467982356863709761389085938173551200631966345295824528664727619479345173822729932680961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2176641225162527243610999142940580659044312235289181823384896331296873743677520679035471554970953416445035201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5376496778054203430505267157012184337321690855901444145457976249593601 : Int) * (270785152333222849 : Int) * (2176641225162527243610999142940580659044312235289181823384896331296873743677520679035471554970953416445035201 : Int) = (1455875499064489314190832547450690833199403723907793506448075889722470440676266817389249 : Int) * 467982356863709761389085938173551200631966345295824528664727619479345173822729932680961 * 4651118131353890427841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F01LogP4 * (q11EdgeS005G035082F01LogY ^ 2)) = N3.frac (1455875499064489314190832547450690833199403723907793506448075889722470440676266817389249) (2176641225162527243610999142940580659044312235289181823384896331296873743677520679035471554970953416445035201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2176641225162527243610999142940580659044312235289181823384896331296873743677520679035471554970953416445035201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2176641225162527243610999142940580659044312235289181823384896331296873743677520679035471554970953416445035201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1455875499064489314190832547450690833199403723907793506448075889722470440676266817389249 : Int) * 2176641225162527243610999142940580659044312235289181823384896331296873743677520679035471554970953416445035201 = (1455875499064489314190832547450690833199403723907793506448075889722470440676266817389249 : Int) * 2176641225162527243610999142940580659044312235289181823384896331296873743677520679035471554970953416445035201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F01LogP4 * (q11EdgeS005G035082F01LogY ^ 2)) = q11EdgeS005G035082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F01LogY ^ 2) 4 q11EdgeS005G035082F01LogP4 q11EdgeS005G035082F01LogP5 q11EdgeS005G035082F01LogP4_exact hBridge19
theorem q11EdgeS005G035082F01LogP6_exact : (q11EdgeS005G035082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082F01LogP6 := by
  have hBridge1 : q11EdgeS005G035082F01LogP6 = N3.frac (394229468792384578333106312372707880916354070144626992609919575428362114635561312499735149205456293750401) (10123815467805776378969697205758710279417656174248813010025210731886793674336444974925110503298152481387753043177743483542195431041) := by simp only [q11EdgeS005G035082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F01LogP5 = N3.frac (1455875499064489314190832547450690833199403723907793506448075889722470440676266817389249) (2176641225162527243610999142940580659044312235289181823384896331296873743677520679035471554970953416445035201) := by simp only [q11EdgeS005G035082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge10 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge9.trans hBridge8
  have hInt11 : (2176641225162527243610999142940580659044312235289181823384896331296873743677520679035471554970953416445035201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10123815467805776378969697205758710279417656174248813010025210731886793674336444974925110503298152481387753043177743483542195431041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1455875499064489314190832547450690833199403723907793506448075889722470440676266817389249 : Int) * (270785152333222849 : Int) * (10123815467805776378969697205758710279417656174248813010025210731886793674336444974925110503298152481387753043177743483542195431041 : Int) = (394229468792384578333106312372707880916354070144626992609919575428362114635561312499735149205456293750401 : Int) * 2176641225162527243610999142940580659044312235289181823384896331296873743677520679035471554970953416445035201 * 4651118131353890427841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F01LogP5 * (q11EdgeS005G035082F01LogY ^ 2)) = N3.frac (394229468792384578333106312372707880916354070144626992609919575428362114635561312499735149205456293750401) (10123815467805776378969697205758710279417656174248813010025210731886793674336444974925110503298152481387753043177743483542195431041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10123815467805776378969697205758710279417656174248813010025210731886793674336444974925110503298152481387753043177743483542195431041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10123815467805776378969697205758710279417656174248813010025210731886793674336444974925110503298152481387753043177743483542195431041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (394229468792384578333106312372707880916354070144626992609919575428362114635561312499735149205456293750401 : Int) * 10123815467805776378969697205758710279417656174248813010025210731886793674336444974925110503298152481387753043177743483542195431041 = (394229468792384578333106312372707880916354070144626992609919575428362114635561312499735149205456293750401 : Int) * 10123815467805776378969697205758710279417656174248813010025210731886793674336444974925110503298152481387753043177743483542195431041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F01LogP5 * (q11EdgeS005G035082F01LogY ^ 2)) = q11EdgeS005G035082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F01LogY ^ 2) 5 q11EdgeS005G035082F01LogP5 q11EdgeS005G035082F01LogP6 q11EdgeS005G035082F01LogP5_exact hBridge19
def q11EdgeS005G035082F01LogPositive : QI := ⟨((745344156249 : Rat) / 1099511627776), ((745344156251 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G035082F01LogPositive_exact : logPos q11EdgeS005G035082F01LogArgument q11EdgeS005G035082F01LogK = q11EdgeS005G035082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082F01LogArgument q11EdgeS005G035082F01LogK q11EdgeS005G035082F01LogDown q11EdgeS005G035082F01LogUp q11EdgeS005G035082F01LogY q11EdgeS005G035082F01LogH0 q11EdgeS005G035082F01LogP6 q11EdgeS005G035082F01LogPositive
    q11EdgeS005G035082F01LogDown_exact q11EdgeS005G035082F01LogUp_exact q11EdgeS005G035082F01LogY_exact q11EdgeS005G035082F01LogH0_exact q11EdgeS005G035082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F01LogDown = N3.frac (33839368161) (34359738368) := by simp only [q11EdgeS005G035082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082F01LogUp = N3.frac (1082859781153) (1099511627776) := by simp only [q11EdgeS005G035082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082F01LogY = N3.frac (-520370207) (68199106529) := by simp only [q11EdgeS005G035082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082F01LogH0 = N3.frac (1077458316427050808036456399662944621918204684019984275896888882993390512249875888626721098338291671823153215284) (1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495) := by simp only [q11EdgeS005G035082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082F01LogP6 = N3.frac (394229468792384578333106312372707880916354070144626992609919575428362114635561312499735149205456293750401) (10123815467805776378969697205758710279417656174248813010025210731886793674336444974925110503298152481387753043177743483542195431041) := by simp only [q11EdgeS005G035082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 34359738368 < (33839368161 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (68199106529 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-520370207 : Int) * 1 < (0 : Int) * 68199106529 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G035082F01LogY) = N3.frac (520370207) (68199106529) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-520370207) (68199106529))
  have hInt18 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-520370207 : Int) * (1077458316427050808036456399662944621918204684019984275896888882993390512249875888626721098338291671823153215284 : Int) * (73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855 : Int) = (-560677207153015929377448080239081223137112908491848809785209178699269400491303951888995803673564193292990306030050643788 : Int) * 68199106529 * 1077437406455450985587444575755587426226934556468145002575523683991952503120372736122558419710621941140292424495 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogH0) = N3.frac (-560677207153015929377448080239081223137112908491848809785209178699269400491303951888995803673564193292990306030050643788) (73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-560677207153015929377448080239081223137112908491848809785209178699269400491303951888995803673564193292990306030050643788 : Int) * (73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855 : Int) = (-1121354414306031858754896160478162446274225816983697619570418357398538800982607903777991607347128386585980612060101287576 : Int) * 1 * 73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogH0)) = N3.frac (-1121354414306031858754896160478162446274225816983697619570418357398538800982607903777991607347128386585980612060101287576) (73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10123815467805776378969697205758710279417656174248813010025210731886793674336444974925110503298152481387753043177743483542195431041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (690435169568824113150906254998411914615652089511089385022510491679621498964314544232064345011527506927049059547622864515929744468102232366689 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (520370207 : Int) * (394229468792384578333106312372707880916354070144626992609919575428362114635561312499735149205456293750401 : Int) * (690435169568824113150906254998411914615652089511089385022510491679621498964314544232064345011527506927049059547622864515929744468102232366689 : Int) = (205145270280993203050806246722392661142974517166452068082211319719008907263864769746678867037219177108348974703007 : Int) * 68199106529 * 10123815467805776378969697205758710279417656174248813010025210731886793674336444974925110503298152481387753043177743483542195431041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G035082F01LogY) * q11EdgeS005G035082F01LogP6) = N3.frac (205145270280993203050806246722392661142974517166452068082211319719008907263864769746678867037219177108348974703007) (690435169568824113150906254998411914615652089511089385022510491679621498964314544232064345011527506927049059547622864515929744468102232366689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (68199106529 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-520370207 : Int) * (-520370207 : Int) * (4651118131353890427841 : Int) = (270785152333222849 : Int) * 68199106529 * 68199106529 := by decide +kernel
  have hBridge37 : (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) = N3.frac (270785152333222849) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G035082F01LogY ^ 2) = (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogY) := pow_two q11EdgeS005G035082F01LogY
  have hBridge39 : (q11EdgeS005G035082F01LogY ^ 2) = N3.frac (270785152333222849) (4651118131353890427841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4651118131353890427841 - (270785152333222849 : Int) * 1) * (4651118131353890427841 : Int) = (4650847346201557204992 : Int) * 1 * 4651118131353890427841 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G035082F01LogY ^ 2)) = N3.frac (4650847346201557204992) (4651118131353890427841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (690435169568824113150906254998411914615652089511089385022510491679621498964314544232064345011527506927049059547622864515929744468102232366689 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4651118131353890427841 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (690394972870463006020511258975062874857355781389312043185392992627906981407488759188423567483896025167046417531998463690064724277037124026368 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4650847346201557204992 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (205145270280993203050806246722392661142974517166452068082211319719008907263864769746678867037219177108348974703007 : Int) * 4651118131353890427841 * (690394972870463006020511258975062874857355781389312043185392992627906981407488759188423567483896025167046417531998463690064724277037124026368 : Int) = (205145270280993203050806246722392661142974517166452068082211319719008907263864769746678867037219177108348974703007 : Int) * 690435169568824113150906254998411914615652089511089385022510491679621498964314544232064345011527506927049059547622864515929744468102232366689 * (4650847346201557204992 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G035082F01LogY) * q11EdgeS005G035082F01LogP6) / ((1 : Rat) - (q11EdgeS005G035082F01LogY ^ 2))) = N3.frac (205145270280993203050806246722392661142974517166452068082211319719008907263864769746678867037219177108348974703007) (690394972870463006020511258975062874857355781389312043185392992627906981407488759188423567483896025167046417531998463690064724277037124026368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (690394972870463006020511258975062874857355781389312043185392992627906981407488759188423567483896025167046417531998463690064724277037124026368 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (345197486435231503010255629487531437428677890694656021592696496313953490703744379594211783741948012583523208765999231845032362138518562013184 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (205145270280993203050806246722392661142974517166452068082211319719008907263864769746678867037219177108348974703007 : Int) * (345197486435231503010255629487531437428677890694656021592696496313953490703744379594211783741948012583523208765999231845032362138518562013184 : Int) = (205145270280993203050806246722392661142974517166452068082211319719008907263864769746678867037219177108348974703007 : Int) * 1 * 690394972870463006020511258975062874857355781389312043185392992627906981407488759188423567483896025167046417531998463690064724277037124026368 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G035082F01LogY) * q11EdgeS005G035082F01LogP6) / ((1 : Rat) - (q11EdgeS005G035082F01LogY ^ 2)))) = N3.frac (205145270280993203050806246722392661142974517166452068082211319719008907263864769746678867037219177108348974703007) (345197486435231503010255629487531437428677890694656021592696496313953490703744379594211783741948012583523208765999231845032362138518562013184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G035082F01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G035082F01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G035082F01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G035082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1082859781153 : Int) * 34359738368 - (33839368161 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge71 : (q11EdgeS005G035082F01LogUp - q11EdgeS005G035082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1082859781152 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (33839368161 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 34359738368 * (1082859781152 : Int) = (1 : Int) * 1099511627776 * (33839368161 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082F01LogUp - q11EdgeS005G035082F01LogDown) / q11EdgeS005G035082F01LogDown) = N3.frac (1) (1082859781152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (345197486435231503010255629487531437428677890694656021592696496313953490703744379594211783741948012583523208765999231845032362138518562013184 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1121354414306031858754896160478162446274225816983697619570418357398538800982607903777991607347128386585980612060101287576 : Int) * 345197486435231503010255629487531437428677890694656021592696496313953490703744379594211783741948012583523208765999231845032362138518562013184 - (205145270280993203050806246722392661142974517166452068082211319719008907263864769746678867037219177108348974703007 : Int) * 73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855) * (56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360 : Int) = (-869208033654434960605770139389402146282632077724111062342369037565223814242818127964103259058004069060152118189484791653223862200953988459387 : Int) * 73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855 * 345197486435231503010255629487531437428677890694656021592696496313953490703744379594211783741948012583523208765999231845032362138518562013184 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F01LogY) * q11EdgeS005G035082F01LogP6) / ((1 : Rat) - (q11EdgeS005G035082F01LogY ^ 2))))) = N3.frac (-869208033654434960605770139389402146282632077724111062342369037565223814242818127964103259058004069060152118189484791653223862200953988459387) (56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G035082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (5431898618871040153187959562820690839360413738691162449149601163082344624149114859871382171384947021129734940184581113284143424306446336000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-869208033654434960605770139389402146282632077724111062342369037565223814242818127964103259058004069060152118189484791653223862200953988459387 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360) * (5431898618871040153187959562820690839360413738691162449149601163082344624149114859871382171384947021129734940184581113284143424306446336000000000000000000000 : Int) = (3682211075026901018205090816112507110453822996809348482276218959628114181006825121571475254093013430537230522376453459626338914585131228031749957357634149237 : Int) * 56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F01LogY) * q11EdgeS005G035082F01LogP6) / ((1 : Rat) - (q11EdgeS005G035082F01LogY ^ 2))))) + ((q11EdgeS005G035082F01LogK : Rat) * L2.lo)) = N3.frac (3682211075026901018205090816112507110453822996809348482276218959628114181006825121571475254093013430537230522376453459626338914585131228031749957357634149237) (5431898618871040153187959562820690839360413738691162449149601163082344624149114859871382171384947021129734940184581113284143424306446336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (345197486435231503010255629487531437428677890694656021592696496313953490703744379594211783741948012583523208765999231845032362138518562013184 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1121354414306031858754896160478162446274225816983697619570418357398538800982607903777991607347128386585980612060101287576 : Int) * 345197486435231503010255629487531437428677890694656021592696496313953490703744379594211783741948012583523208765999231845032362138518562013184 + (205145270280993203050806246722392661142974517166452068082211319719008907263864769746678867037219177108348974703007 : Int) * 73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855) * (56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360 : Int) = (-869208033654434960605770071691462953554875070958049643952790860383633149313635660834367751785064671984778101785458669370895416445792336467077 : Int) * 73480268461184774058816176266838517548223638345682387025667119092529700739014505141009568065870599116671570792346194027855 * 345197486435231503010255629487531437428677890694656021592696496313953490703744379594211783741948012583523208765999231845032362138518562013184 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F01LogY) * q11EdgeS005G035082F01LogP6) / ((1 : Rat) - (q11EdgeS005G035082F01LogY ^ 2))))) = N3.frac (-869208033654434960605770071691462953554875070958049643952790860383633149313635660834367751785064671984778101785458669370895416445792336467077) (56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1082859781152 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-869208033654434960605770071691462953554875070958049643952790860383633149313635660834367751785064671984778101785458669370895416445792336467077 : Int) * 1082859781152 + (1 : Int) * 56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360) * (56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360 : Int) = (-869208033601835735615421930025502177297901270594259205687984627870557317799476950403912029976688011440444735623120188549882798035841046795397 : Int) * 56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360 * 1082859781152 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F01LogY) * q11EdgeS005G035082F01LogP6) / ((1 : Rat) - (q11EdgeS005G035082F01LogY ^ 2))))) + ((q11EdgeS005G035082F01LogUp - q11EdgeS005G035082F01LogDown) / q11EdgeS005G035082F01LogDown)) = N3.frac (-869208033601835735615421930025502177297901270594259205687984627870557317799476950403912029976688011440444735623120188549882798035841046795397) (56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G035082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (5431898618871040153187959562820690839360413738691162449149601163082344624149114859871382171384947021129734940184581113284143424306446336000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-869208033601835735615421930025502177297901270594259205687984627870557317799476950403912029976688011440444735623120188549882798035841046795397 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360) * (5431898618871040153187959562820690839360413738691162449149601163082344624149114859871382171384947021129734940184581113284143424306446336000000000000000000000 : Int) = (3682211075031917271204139601763305256413812829305542801412849615075052194084192532179003325977877654041559472007551827811346238194626659447157170545124189323 : Int) * 56957585261813197996692178865442687175731851964618243562794921891802325966117822633044944317421422076281329446389873254430339752855562732175360 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F01LogY) * q11EdgeS005G035082F01LogP6) / ((1 : Rat) - (q11EdgeS005G035082F01LogY ^ 2))))) + ((q11EdgeS005G035082F01LogUp - q11EdgeS005G035082F01LogDown) / q11EdgeS005G035082F01LogDown)) + ((q11EdgeS005G035082F01LogK : Rat) * L2.hi)) = N3.frac (3682211075031917271204139601763305256413812829305542801412849615075052194084192532179003325977877654041559472007551827811346238194626659447157170545124189323) (5431898618871040153187959562820690839360413738691162449149601163082344624149114859871382171384947021129734940184581113284143424306446336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5431898618871040153187959562820690839360413738691162449149601163082344624149114859871382171384947021129734940184581113284143424306446336000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (745344156249 : Int) * 5431898618871040153187959562820690839360413738691162449149601163082344624149114859871382171384947021129734940184581113284143424306446336000000000000000000000 ≤ (3682211075026901018205090816112507110453822996809348482276218959628114181006825121571475254093013430537230522376453459626338914585131228031749957357634149237 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (3682211075026901018205090816112507110453822996809348482276218959628114181006825121571475254093013430537230522376453459626338914585131228031749957357634149237 : Int) * 1099511627776 < ((745344156249 : Int)+1) * 5431898618871040153187959562820690839360413738691162449149601163082344624149114859871382171384947021129734940184581113284143424306446336000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F01LogY) * q11EdgeS005G035082F01LogP6) / ((1 : Rat) - (q11EdgeS005G035082F01LogY ^ 2))))) + ((q11EdgeS005G035082F01LogK : Rat) * L2.lo))) = N3.frac (745344156249) 1099511627776 := root129_rdn_cert (745344156249 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5431898618871040153187959562820690839360413738691162449149601163082344624149114859871382171384947021129734940184581113284143424306446336000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((745344156251 : Int)-1) * 5431898618871040153187959562820690839360413738691162449149601163082344624149114859871382171384947021129734940184581113284143424306446336000000000000000000000 < (3682211075031917271204139601763305256413812829305542801412849615075052194084192532179003325977877654041559472007551827811346238194626659447157170545124189323 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (3682211075031917271204139601763305256413812829305542801412849615075052194084192532179003325977877654041559472007551827811346238194626659447157170545124189323 : Int) * 1099511627776 ≤ (745344156251 : Int) * 5431898618871040153187959562820690839360413738691162449149601163082344624149114859871382171384947021129734940184581113284143424306446336000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F01LogY) * q11EdgeS005G035082F01LogP6) / ((1 : Rat) - (q11EdgeS005G035082F01LogY ^ 2))))) + ((q11EdgeS005G035082F01LogUp - q11EdgeS005G035082F01LogDown) / q11EdgeS005G035082F01LogDown)) + ((q11EdgeS005G035082F01LogK : Rat) * L2.hi))) = N3.frac (745344156251) 1099511627776 := root129_rup_cert (745344156251 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G035082F01LogPositive.lo = N3.frac (745344156249) (1099511627776) := by simp only [q11EdgeS005G035082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G035082F01LogPositive.hi = N3.frac (745344156251) (1099511627776) := by simp only [q11EdgeS005G035082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (745344156249 : Int) * 1099511627776 = (745344156249 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F01LogY) * q11EdgeS005G035082F01LogP6) / ((1 : Rat) - (q11EdgeS005G035082F01LogY ^ 2))))) + ((q11EdgeS005G035082F01LogK : Rat) * L2.lo))) = q11EdgeS005G035082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (745344156251 : Int) * 1099511627776 = (745344156251 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G035082F01LogY * q11EdgeS005G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F01LogY) * q11EdgeS005G035082F01LogP6) / ((1 : Rat) - (q11EdgeS005G035082F01LogY ^ 2))))) + ((q11EdgeS005G035082F01LogUp - q11EdgeS005G035082F01LogDown) / q11EdgeS005G035082F01LogDown)) + ((q11EdgeS005G035082F01LogK : Rat) * L2.hi))) = q11EdgeS005G035082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G035082F01LogValue : QI := ⟨((745344156249 : Rat) / 1099511627776), ((745344156251 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G035082F01LogValue_exact : logI q11EdgeS005G035082F01LogArgument = q11EdgeS005G035082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082F01LogArgument q11EdgeS005G035082F01LogK q11EdgeS005G035082F01LogPositive q11EdgeS005G035082F01LogValue q11EdgeS005G035082F01LogK_exact q11EdgeS005G035082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F01LogArgument = N3.frac (130324485940554499373163789875387261476361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 66164285611861082016257581382184025000000 < (130324485940554499373163789875387261476361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082F01LogPositive.lo = N3.frac (745344156249) (1099511627776) := by simp only [q11EdgeS005G035082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082F01LogPositive.hi = N3.frac (745344156251) (1099511627776) := by simp only [q11EdgeS005G035082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082F01LogValue.lo = N3.frac (745344156249) (1099511627776) := by simp only [q11EdgeS005G035082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082F01LogValue.hi = N3.frac (745344156251) (1099511627776) := by simp only [q11EdgeS005G035082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (745344156249 : Int) * 1099511627776 = (745344156249 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082F01LogPositive.lo = q11EdgeS005G035082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (745344156251 : Int) * 1099511627776 = (745344156251 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082F01LogPositive.hi = q11EdgeS005G035082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082F01AtanMagnitude : Rat := ((355190591098039958269 : Rat) / 64530070013750000000)
def q11EdgeS005G035082F01AtanReduced : Rat := ((64530070013750000000 : Rat) / 355190591098039958269)
def q11EdgeS005G035082F01AtanRatio : Rat := ((-97070311043039958269 : Rat) / 1485292434405909833076)
def q11EdgeS005G035082F01AtanDown : Rat := ((-8982232491 : Rat) / 137438953472)
def q11EdgeS005G035082F01AtanUp : Rat := ((-71857859927 : Rat) / 1099511627776)
def q11EdgeS005G035082F01AtanIndex : Nat := 1
theorem q11EdgeS005G035082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082F01AtanArgument = q11EdgeS005G035082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082F01AtanArgument = N3.frac (355190591098039958269) (64530070013750000000) := by simp only [q11EdgeS005G035082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 64530070013750000000 ≤ (355190591098039958269 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G035082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G035082F01AtanMagnitude = N3.frac (355190591098039958269) (64530070013750000000) := by simp only [q11EdgeS005G035082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (355190591098039958269 : Int) * 64530070013750000000 = (355190591098039958269 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082F01AtanArgument = q11EdgeS005G035082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G035082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082F01AtanMagnitude = q11EdgeS005G035082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G035082F01AtanMagnitude = N3.frac (355190591098039958269) (64530070013750000000) := by simp only [q11EdgeS005G035082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 64530070013750000000 < (355190591098039958269 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (355190591098039958269 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (355190591098039958269 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 64530070013750000000 * (355190591098039958269 : Int) = (64530070013750000000 : Int) * 1 * (355190591098039958269 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082F01AtanMagnitude) = N3.frac (64530070013750000000) (355190591098039958269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082F01AtanReduced = N3.frac (64530070013750000000) (355190591098039958269) := by simp only [q11EdgeS005G035082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (355190591098039958269 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (355190591098039958269 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (64530070013750000000 : Int) * 355190591098039958269 = (64530070013750000000 : Int) * 355190591098039958269 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082F01AtanMagnitude) = q11EdgeS005G035082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082F01AtanIndex_exact : atIdx q11EdgeS005G035082F01AtanReduced = q11EdgeS005G035082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G035082F01AtanReduced = N3.frac (64530070013750000000) (355190591098039958269) := by simp only [q11EdgeS005G035082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (355190591098039958269 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 355190591098039958269 ≤ (64530070013750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (355190591098039958269 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (64530070013750000000 : Int) * 8 < (3 : Int) * 355190591098039958269 := by decide +kernel
  have hBridge25 : q11EdgeS005G035082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G035082F01AtanIndex]
theorem q11EdgeS005G035082F01AtanRatio_exact : (q11EdgeS005G035082F01AtanReduced - (q11EdgeS005G035082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082F01AtanReduced * ((q11EdgeS005G035082F01AtanIndex : Rat) / 4)) = q11EdgeS005G035082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G035082F01AtanReduced = N3.frac (64530070013750000000) (355190591098039958269) := by simp only [q11EdgeS005G035082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G035082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G035082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G035082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (355190591098039958269 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1420762364392159833076 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((64530070013750000000 : Int) * 4 - (1 : Int) * 355190591098039958269) * (1420762364392159833076 : Int) = (-97070311043039958269 : Int) * 355190591098039958269 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082F01AtanReduced - ((q11EdgeS005G035082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-97070311043039958269) (1420762364392159833076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (355190591098039958269 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (355190591098039958269 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64530070013750000000 : Int) * (1 : Int) * (355190591098039958269 : Int) = (16132517503437500000 : Int) * 355190591098039958269 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F01AtanReduced * ((q11EdgeS005G035082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (16132517503437500000) (355190591098039958269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (355190591098039958269 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (355190591098039958269 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 355190591098039958269 + (16132517503437500000 : Int) * 1) * (355190591098039958269 : Int) = (371323108601477458269 : Int) * 1 * 355190591098039958269 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082F01AtanReduced * ((q11EdgeS005G035082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (371323108601477458269) (355190591098039958269) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1420762364392159833076 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (355190591098039958269 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1485292434405909833076 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (371323108601477458269 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-97070311043039958269 : Int) * 355190591098039958269 * (1485292434405909833076 : Int) = (-97070311043039958269 : Int) * 1420762364392159833076 * (371323108601477458269 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082F01AtanReduced - ((q11EdgeS005G035082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082F01AtanReduced * ((q11EdgeS005G035082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-97070311043039958269) (1485292434405909833076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082F01AtanRatio = N3.frac (-97070311043039958269) (1485292434405909833076) := by simp only [q11EdgeS005G035082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1485292434405909833076 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1485292434405909833076 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-97070311043039958269 : Int) * 1485292434405909833076 = (-97070311043039958269 : Int) * 1485292434405909833076 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082F01AtanReduced - ((q11EdgeS005G035082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082F01AtanReduced * ((q11EdgeS005G035082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082F01AtanDown_exact : rdn q11EdgeS005G035082F01AtanRatio = q11EdgeS005G035082F01AtanDown := by
  have hBridge1 : q11EdgeS005G035082F01AtanRatio = N3.frac (-97070311043039958269) (1485292434405909833076) := by simp only [q11EdgeS005G035082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1485292434405909833076 : Nat) := by decide +kernel
  have hInt3 : (-71857859928 : Int) * 1485292434405909833076 ≤ (-97070311043039958269 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-97070311043039958269 : Int) * 1099511627776 < ((-71857859928 : Int)+1) * 1485292434405909833076 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082F01AtanRatio) = N3.frac (-71857859928) 1099511627776 := root129_rdn_cert (-71857859928 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-71857859928 : Int) * 137438953472 = (-8982232491 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082F01AtanRatio) = q11EdgeS005G035082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082F01AtanUp_exact : rup q11EdgeS005G035082F01AtanRatio = q11EdgeS005G035082F01AtanUp := by
  have hBridge1 : q11EdgeS005G035082F01AtanRatio = N3.frac (-97070311043039958269) (1485292434405909833076) := by simp only [q11EdgeS005G035082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1485292434405909833076 : Nat) := by decide +kernel
  have hInt3 : ((-71857859927 : Int)-1) * 1485292434405909833076 < (-97070311043039958269 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-97070311043039958269 : Int) * 1099511627776 ≤ (-71857859927 : Int) * 1485292434405909833076 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082F01AtanRatio) = N3.frac (-71857859927) 1099511627776 := root129_rup_cert (-71857859927 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082F01AtanUp = N3.frac (-71857859927) (1099511627776) := by simp only [q11EdgeS005G035082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-71857859927 : Int) * 1099511627776 = (-71857859927 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082F01AtanRatio) = q11EdgeS005G035082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082F01AtanH0 : Rat := ((924574579176254678334062444784779811234734112024238057559584548517574635348014570764178060164479839765108898412053 : Rat) / (385 * 2 ^ 370))
def q11EdgeS005G035082F01AtanH1 : Rat := ((48890945692757735241942052233617374150459123541144918526957507156747351938466023095659547081 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS005G035082F01AtanH2 : Rat := ((517400887781651863031901924962350489654909376555495775800802816370853 : Rat) / (385 * 2 ^ 222))
def q11EdgeS005G035082F01AtanH3 : Rat := ((3911937954723729370269472891920139868046063831 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G035082F01AtanH4 : Rat := ((207058000741563004816895 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G035082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082F01AtanP1 : Rat := ((80680500522376065081 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G035082F01AtanP2 : Rat := ((6509343164541124510411994369509147536561 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G035082F01AtanP3 : Rat := ((525177064587085264617191860481083010713225776083419762926441 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G035082F01AtanP4 : Rat := ((42371548433758261161739140481310339707978103000993796417585938464004134831706721 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G035082F01AtanP5 : Rat := ((3418557735543716131875343773648398778019499018624668060039099113355222444272599216341229071401109401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G035082F01AtanP6 : Rat := ((275810949168307527523308918354943795292606283450302223058079769658062478257792516894593716035672683133135620312376926481 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G035082F01AtanH6_exact : hsum (-q11EdgeS005G035082F01AtanDown ^ 2) 6 0 = q11EdgeS005G035082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge8 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (-80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082F01AtanH5_exact : hsum (-q11EdgeS005G035082F01AtanDown ^ 2) 5 1 = q11EdgeS005G035082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge8 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (-80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-80680500522376065081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH6)) = q11EdgeS005G035082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F01AtanDown ^ 2) 5 0 q11EdgeS005G035082F01AtanH6 q11EdgeS005G035082F01AtanH5 q11EdgeS005G035082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e8678400aa216044 : q11EdgeS005G035082F01AtanH4 = N3.frac (207058000741563004816895) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanH4_exact : hsum (-q11EdgeS005G035082F01AtanDown ^ 2) 4 2 = q11EdgeS005G035082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge8 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (-80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F01AtanH4 = N3.frac (207058000741563004816895) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e8678400aa216044
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-80680500522376065081 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-80680500522376065081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH5) = N3.frac (-80680500522376065081) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-80680500522376065081 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207058000741563004816895 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH5)) = N3.frac (207058000741563004816895) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207058000741563004816895 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207058000741563004816895 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH5)) = q11EdgeS005G035082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F01AtanDown ^ 2) 4 1 q11EdgeS005G035082F01AtanH5 q11EdgeS005G035082F01AtanH4 q11EdgeS005G035082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8607d86e2b5d9673 : q11EdgeS005G035082F01AtanH3 = N3.frac (3911937954723729370269472891920139868046063831) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanH3_exact : hsum (-q11EdgeS005G035082F01AtanDown ^ 2) 3 3 = q11EdgeS005G035082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge8 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (-80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F01AtanH3 = N3.frac (3911937954723729370269472891920139868046063831) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8607d86e2b5d9673
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F01AtanH4 = N3.frac (207058000741563004816895) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e8678400aa216044
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-80680500522376065081 : Int) * (207058000741563004816895 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1856171459665757520116217723710251000927055 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH4) = N3.frac (-1856171459665757520116217723710251000927055) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1856171459665757520116217723710251000927055 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3911937954723729370269472891920139868046063831 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH4)) = N3.frac (3911937954723729370269472891920139868046063831) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3911937954723729370269472891920139868046063831 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3911937954723729370269472891920139868046063831 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH4)) = q11EdgeS005G035082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F01AtanDown ^ 2) 3 2 q11EdgeS005G035082F01AtanH4 q11EdgeS005G035082F01AtanH3 q11EdgeS005G035082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1416c5f8af4605e0 : q11EdgeS005G035082F01AtanH2 = N3.frac (517400887781651863031901924962350489654909376555495775800802816370853) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanH2_exact : hsum (-q11EdgeS005G035082F01AtanDown ^ 2) 2 4 = q11EdgeS005G035082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge8 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (-80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F01AtanH2 = N3.frac (517400887781651863031901924962350489654909376555495775800802816370853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1416c5f8af4605e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F01AtanH3 = N3.frac (3911937954723729370269472891920139868046063831) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8607d86e2b5d9673
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-80680500522376065081 : Int) * (3911937954723729370269472891920139868046063831 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-315617112199590603087623092555480162521130715682048892088336185311 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH3) = N3.frac (-315617112199590603087623092555480162521130715682048892088336185311) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-315617112199590603087623092555480162521130715682048892088336185311 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517400887781651863031901924962350489654909376555495775800802816370853 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH3)) = N3.frac (517400887781651863031901924962350489654909376555495775800802816370853) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517400887781651863031901924962350489654909376555495775800802816370853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517400887781651863031901924962350489654909376555495775800802816370853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH3)) = q11EdgeS005G035082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F01AtanDown ^ 2) 2 3 q11EdgeS005G035082F01AtanH3 q11EdgeS005G035082F01AtanH2 q11EdgeS005G035082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_16fd1eb8d025a0c6 : q11EdgeS005G035082F01AtanH1 = N3.frac (48890945692757735241942052233617374150459123541144918526957507156747351938466023095659547081) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanH1_exact : hsum (-q11EdgeS005G035082F01AtanDown ^ 2) 1 5 = q11EdgeS005G035082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge8 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (-80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F01AtanH1 = N3.frac (48890945692757735241942052233617374150459123541144918526957507156747351938466023095659547081) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_16fd1eb8d025a0c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F01AtanH2 = N3.frac (517400887781651863031901924962350489654909376555495775800802816370853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1416c5f8af4605e0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-80680500522376065081 : Int) * (517400887781651863031901924962350489654909376555495775800802816370853 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-41744162596945402964140714577762616613944893813890834658207468614149362363088798959484093 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH2) = N3.frac (-41744162596945402964140714577762616613944893813890834658207468614149362363088798959484093) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-41744162596945402964140714577762616613944893813890834658207468614149362363088798959484093 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48890945692757735241942052233617374150459123541144918526957507156747351938466023095659547081 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH2)) = N3.frac (48890945692757735241942052233617374150459123541144918526957507156747351938466023095659547081) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48890945692757735241942052233617374150459123541144918526957507156747351938466023095659547081 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48890945692757735241942052233617374150459123541144918526957507156747351938466023095659547081 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH2)) = q11EdgeS005G035082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F01AtanDown ^ 2) 1 4 q11EdgeS005G035082F01AtanH2 q11EdgeS005G035082F01AtanH1 q11EdgeS005G035082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_75f8e8731f534b10 : q11EdgeS005G035082F01AtanH0 = N3.frac (924574579176254678334062444784779811234734112024238057559584548517574635348014570764178060164479839765108898412053) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanH0_exact : hsum (-q11EdgeS005G035082F01AtanDown ^ 2) 0 6 = q11EdgeS005G035082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge8 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (-80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F01AtanH0 = N3.frac (924574579176254678334062444784779811234734112024238057559584548517574635348014570764178060164479839765108898412053) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_75f8e8731f534b10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F01AtanH1 = N3.frac (48890945692757735241942052233617374150459123541144918526957507156747351938466023095659547081) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_16fd1eb8d025a0c6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-80680500522376065081 : Int) * (48890945692757735241942052233617374150459123541144918526957507156747351938466023095659547081 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-1314848656501333429086385693448418437854976057377968268057844099283450713168661986950632958731373718201146526187 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH1) = N3.frac (-1314848656501333429086385693448418437854976057377968268057844099283450713168661986950632958731373718201146526187) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-1314848656501333429086385693448418437854976057377968268057844099283450713168661986950632958731373718201146526187 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (924574579176254678334062444784779811234734112024238057559584548517574635348014570764178060164479839765108898412053 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH1)) = N3.frac (924574579176254678334062444784779811234734112024238057559584548517574635348014570764178060164479839765108898412053) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (924574579176254678334062444784779811234734112024238057559584548517574635348014570764178060164479839765108898412053 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (924574579176254678334062444784779811234734112024238057559584548517574635348014570764178060164479839765108898412053 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082F01AtanDown ^ 2)) * q11EdgeS005G035082F01AtanH1)) = q11EdgeS005G035082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F01AtanDown ^ 2) 0 5 q11EdgeS005G035082F01AtanH1 q11EdgeS005G035082F01AtanH0 q11EdgeS005G035082F01AtanH1_exact hBridge33
theorem q11EdgeS005G035082F01AtanP0_exact : (q11EdgeS005G035082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G035082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6e6dccab2b81ea44 : q11EdgeS005G035082F01AtanP1 = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanP1_exact : (q11EdgeS005G035082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G035082F01AtanP1 = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6e6dccab2b81ea44
  have hBridge2 : q11EdgeS005G035082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge10 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (80680500522376065081 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F01AtanP0 * (q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80680500522376065081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (80680500522376065081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F01AtanP0 * (q11EdgeS005G035082F01AtanDown ^ 2)) = q11EdgeS005G035082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F01AtanDown ^ 2) 0 q11EdgeS005G035082F01AtanP0 q11EdgeS005G035082F01AtanP1 q11EdgeS005G035082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_95de36d2ed2ef9af : q11EdgeS005G035082F01AtanP2 = N3.frac (6509343164541124510411994369509147536561) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanP2_exact : (q11EdgeS005G035082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G035082F01AtanP2 = N3.frac (6509343164541124510411994369509147536561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_95de36d2ed2ef9af
  have hBridge2 : q11EdgeS005G035082F01AtanP1 = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6e6dccab2b81ea44
  have hBridge3 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge10 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80680500522376065081 : Int) * (80680500522376065081 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (6509343164541124510411994369509147536561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F01AtanP1 * (q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (6509343164541124510411994369509147536561) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6509343164541124510411994369509147536561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (6509343164541124510411994369509147536561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F01AtanP1 * (q11EdgeS005G035082F01AtanDown ^ 2)) = q11EdgeS005G035082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F01AtanDown ^ 2) 1 q11EdgeS005G035082F01AtanP1 q11EdgeS005G035082F01AtanP2 q11EdgeS005G035082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e2d448dc274c3faa : q11EdgeS005G035082F01AtanP3 = N3.frac (525177064587085264617191860481083010713225776083419762926441) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanP3_exact : (q11EdgeS005G035082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G035082F01AtanP3 = N3.frac (525177064587085264617191860481083010713225776083419762926441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e2d448dc274c3faa
  have hBridge2 : q11EdgeS005G035082F01AtanP2 = N3.frac (6509343164541124510411994369509147536561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_95de36d2ed2ef9af
  have hBridge3 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge10 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6509343164541124510411994369509147536561 : Int) * (80680500522376065081 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (525177064587085264617191860481083010713225776083419762926441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F01AtanP2 * (q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (525177064587085264617191860481083010713225776083419762926441) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (525177064587085264617191860481083010713225776083419762926441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (525177064587085264617191860481083010713225776083419762926441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F01AtanP2 * (q11EdgeS005G035082F01AtanDown ^ 2)) = q11EdgeS005G035082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F01AtanDown ^ 2) 2 q11EdgeS005G035082F01AtanP2 q11EdgeS005G035082F01AtanP3 q11EdgeS005G035082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c06395e3d703ab40 : q11EdgeS005G035082F01AtanP4 = N3.frac (42371548433758261161739140481310339707978103000993796417585938464004134831706721) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanP4_exact : (q11EdgeS005G035082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G035082F01AtanP4 = N3.frac (42371548433758261161739140481310339707978103000993796417585938464004134831706721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c06395e3d703ab40
  have hBridge2 : q11EdgeS005G035082F01AtanP3 = N3.frac (525177064587085264617191860481083010713225776083419762926441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e2d448dc274c3faa
  have hBridge3 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge10 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (525177064587085264617191860481083010713225776083419762926441 : Int) * (80680500522376065081 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (42371548433758261161739140481310339707978103000993796417585938464004134831706721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F01AtanP3 * (q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (42371548433758261161739140481310339707978103000993796417585938464004134831706721) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42371548433758261161739140481310339707978103000993796417585938464004134831706721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (42371548433758261161739140481310339707978103000993796417585938464004134831706721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F01AtanP3 * (q11EdgeS005G035082F01AtanDown ^ 2)) = q11EdgeS005G035082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F01AtanDown ^ 2) 3 q11EdgeS005G035082F01AtanP3 q11EdgeS005G035082F01AtanP4 q11EdgeS005G035082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3373248034891656 : q11EdgeS005G035082F01AtanP5 = N3.frac (3418557735543716131875343773648398778019499018624668060039099113355222444272599216341229071401109401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanP5_exact : (q11EdgeS005G035082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G035082F01AtanP5 = N3.frac (3418557735543716131875343773648398778019499018624668060039099113355222444272599216341229071401109401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3373248034891656
  have hBridge2 : q11EdgeS005G035082F01AtanP4 = N3.frac (42371548433758261161739140481310339707978103000993796417585938464004134831706721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c06395e3d703ab40
  have hBridge3 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge10 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42371548433758261161739140481310339707978103000993796417585938464004134831706721 : Int) * (80680500522376065081 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (3418557735543716131875343773648398778019499018624668060039099113355222444272599216341229071401109401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F01AtanP4 * (q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (3418557735543716131875343773648398778019499018624668060039099113355222444272599216341229071401109401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3418557735543716131875343773648398778019499018624668060039099113355222444272599216341229071401109401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (3418557735543716131875343773648398778019499018624668060039099113355222444272599216341229071401109401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F01AtanP4 * (q11EdgeS005G035082F01AtanDown ^ 2)) = q11EdgeS005G035082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F01AtanDown ^ 2) 4 q11EdgeS005G035082F01AtanP4 q11EdgeS005G035082F01AtanP5 q11EdgeS005G035082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9e302b52edfc2e1d : q11EdgeS005G035082F01AtanP6 = N3.frac (275810949168307527523308918354943795292606283450302223058079769658062478257792516894593716035672683133135620312376926481) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanP6_exact : (q11EdgeS005G035082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G035082F01AtanP6 = N3.frac (275810949168307527523308918354943795292606283450302223058079769658062478257792516894593716035672683133135620312376926481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9e302b52edfc2e1d
  have hBridge2 : q11EdgeS005G035082F01AtanP5 = N3.frac (3418557735543716131875343773648398778019499018624668060039099113355222444272599216341229071401109401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3373248034891656
  have hBridge3 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8982232491 : Int) * (-8982232491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (80680500522376065081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F01AtanDown ^ 2) = (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanDown) := pow_two q11EdgeS005G035082F01AtanDown
  have hBridge10 : (q11EdgeS005G035082F01AtanDown ^ 2) = N3.frac (80680500522376065081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3418557735543716131875343773648398778019499018624668060039099113355222444272599216341229071401109401 : Int) * (80680500522376065081 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (275810949168307527523308918354943795292606283450302223058079769658062478257792516894593716035672683133135620312376926481 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F01AtanP5 * (q11EdgeS005G035082F01AtanDown ^ 2)) = N3.frac (275810949168307527523308918354943795292606283450302223058079769658062478257792516894593716035672683133135620312376926481) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (275810949168307527523308918354943795292606283450302223058079769658062478257792516894593716035672683133135620312376926481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (275810949168307527523308918354943795292606283450302223058079769658062478257792516894593716035672683133135620312376926481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F01AtanP5 * (q11EdgeS005G035082F01AtanDown ^ 2)) = q11EdgeS005G035082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F01AtanDown ^ 2) 5 q11EdgeS005G035082F01AtanP5 q11EdgeS005G035082F01AtanP6 q11EdgeS005G035082F01AtanP5_exact hBridge19
def q11EdgeS005G035082F01AtanSeries : QI := ⟨((-2039338282281426537028610804837092874893308378123307472098195098401028044938955758320848212051281329511051773095311302766896947793808657686115724251 : Rat) / (5005 * 2 ^ 481)), ((-2039338282253004099626632738827445906885000341884325179132916204203189562526171481224267393418707288044331093990209400189847371406573606820121334821 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS005G035082F01AtanShifted : QI := ⟨((535576553376169183756475968651382437753049221358816013945832046305558014538053183282874117829499354426952360963554416722111691983816290587251621135717632805406997 : Rat) / (477313995361328125 * 2 ^ 481)), ((535576553378879758618429272177972130105398275006757744674588553131385728013565172821856581746635141359089774683535897496005936325503074516729432749096095737214699 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G035082F01AtanPositive : QI := ⟨((4145567004331450974619716266251820256807890778639344188129881589506144342536656716483918729884136921463715702392680064350618351186731984248921972382320538896533781 : Rat) / (477313995361328125 * 2 ^ 481)), ((4145567004334161549496570112509057552307808434024417798055064233973915206160608190221399905914455660255043229223998040825019696387357595833802651425694384011376363 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G035082F01AtanValue : QI := ⟨((764753876315 : Rat) / 549755813888), ((191188469079 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_841a869345fafac5 : q11EdgeS005G035082F01AtanSeries.lo = N3.frac (-2039338282281426537028610804837092874893308378123307472098195098401028044938955758320848212051281329511051773095311302766896947793808657686115724251) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_370445bc18133982 : q11EdgeS005G035082F01AtanSeries.hi = N3.frac (-2039338282253004099626632738827445906885000341884325179132916204203189562526171481224267393418707288044331093990209400189847371406573606820121334821) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanSeries_exact : atser q11EdgeS005G035082F01AtanRatio = q11EdgeS005G035082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082F01AtanRatio q11EdgeS005G035082F01AtanDown q11EdgeS005G035082F01AtanUp q11EdgeS005G035082F01AtanH0 q11EdgeS005G035082F01AtanP6 q11EdgeS005G035082F01AtanSeries
    q11EdgeS005G035082F01AtanDown_exact q11EdgeS005G035082F01AtanUp_exact q11EdgeS005G035082F01AtanH0_exact q11EdgeS005G035082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F01AtanDown = N3.frac (-8982232491) (137438953472) := by simp only [q11EdgeS005G035082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082F01AtanUp = N3.frac (-71857859927) (1099511627776) := by simp only [q11EdgeS005G035082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082F01AtanH0 = N3.frac (924574579176254678334062444784779811234734112024238057559584548517574635348014570764178060164479839765108898412053) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_75f8e8731f534b10
  have hBridge7 : q11EdgeS005G035082F01AtanP6 = N3.frac (275810949168307527523308918354943795292606283450302223058079769658062478257792516894593716035672683133135620312376926481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_9e302b52edfc2e1d
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-8982232491 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-8982232491 : Int) * (924574579176254678334062444784779811234734112024238057559584548517574635348014570764178060164479839765108898412053 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (-8304743825429606787422969443568742722753475568770144860130428500156124774140413569859418870918743620852634955469960762614023 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanH0) = N3.frac (-8304743825429606787422969443568742722753475568770144860130428500156124774140413569859418870918743620852634955469960762614023) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G035082F01AtanDown) = N3.frac (8982232491) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-8982232491) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (8982232491 : Int) * (275810949168307527523308918354943795292606283450302223058079769658062478257792516894593716035672683133135620312376926481 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2477398068993121301199742126277842428556101011278060211721813487092444752315125019187286098420046889479598447479271598476356494171 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G035082F01AtanDown) * q11EdgeS005G035082F01AtanP6) = N3.frac (2477398068993121301199742126277842428556101011278060211721813487092444752315125019187286098420046889479598447479271598476356494171) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2477398068993121301199742126277842428556101011278060211721813487092444752315125019187286098420046889479598447479271598476356494171 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2477398068993121301199742126277842428556101011278060211721813487092444752315125019187286098420046889479598447479271598476356494171 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G035082F01AtanDown) * q11EdgeS005G035082F01AtanP6) / (13 : Rat)) = N3.frac (2477398068993121301199742126277842428556101011278060211721813487092444752315125019187286098420046889479598447479271598476356494171) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-8304743825429606787422969443568742722753475568770144860130428500156124774140413569859418870918743620852634955469960762614023 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2477398068993121301199742126277842428556101011278060211721813487092444752315125019187286098420046889479598447479271598476356494171 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-2039338282281426537028610804837092874893308378123307472098195098401028044938955758320848212051281329511051773095311302766896947793808657686115724251 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanH0) - (((-q11EdgeS005G035082F01AtanDown) * q11EdgeS005G035082F01AtanP6) / (13 : Rat))) = N3.frac (-2039338282281426537028610804837092874893308378123307472098195098401028044938955758320848212051281329511051773095311302766896947793808657686115724251) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-8304743825429606787422969443568742722753475568770144860130428500156124774140413569859418870918743620852634955469960762614023 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2477398068993121301199742126277842428556101011278060211721813487092444752315125019187286098420046889479598447479271598476356494171 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-2039338282281424629432097680133690951091871144184637483900416414294665019142570697138388929405016555300755989659206403476092388754677830891615212581 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanH0) + (((-q11EdgeS005G035082F01AtanDown) * q11EdgeS005G035082F01AtanP6) / (13 : Rat))) = N3.frac (-2039338282281424629432097680133690951091871144184637483900416414294665019142570697138388929405016555300755989659206403476092388754677830891615212581) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-71857859927 : Int) * 137438953472 - (-8982232491 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G035082F01AtanUp - q11EdgeS005G035082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-2039338282281424629432097680133690951091871144184637483900416414294665019142570697138388929405016555300755989659206403476092388754677830891615212581 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-2039338282253004099626632738827445906885000341884325179132916204203189562526171481224267393418707288044331093990209400189847371406573606820121334821 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanH0) + (((-q11EdgeS005G035082F01AtanDown) * q11EdgeS005G035082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G035082F01AtanUp - q11EdgeS005G035082F01AtanDown)) = N3.frac (-2039338282253004099626632738827445906885000341884325179132916204203189562526171481224267393418707288044331093990209400189847371406573606820121334821) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G035082F01AtanSeries.lo = N3.frac (-2039338282281426537028610804837092874893308378123307472098195098401028044938955758320848212051281329511051773095311302766896947793808657686115724251) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_841a869345fafac5
  have hBridge53 : q11EdgeS005G035082F01AtanSeries.hi = N3.frac (-2039338282253004099626632738827445906885000341884325179132916204203189562526171481224267393418707288044331093990209400189847371406573606820121334821) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_370445bc18133982
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-2039338282281426537028610804837092874893308378123307472098195098401028044938955758320848212051281329511051773095311302766896947793808657686115724251 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-2039338282281426537028610804837092874893308378123307472098195098401028044938955758320848212051281329511051773095311302766896947793808657686115724251 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanH0) - (((-q11EdgeS005G035082F01AtanDown) * q11EdgeS005G035082F01AtanP6) / (13 : Rat))) = q11EdgeS005G035082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-2039338282253004099626632738827445906885000341884325179132916204203189562526171481224267393418707288044331093990209400189847371406573606820121334821 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-2039338282253004099626632738827445906885000341884325179132916204203189562526171481224267393418707288044331093990209400189847371406573606820121334821 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G035082F01AtanDown * q11EdgeS005G035082F01AtanH0) + (((-q11EdgeS005G035082F01AtanDown) * q11EdgeS005G035082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G035082F01AtanUp - q11EdgeS005G035082F01AtanDown)) = q11EdgeS005G035082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a74d6a6fd872a6a3 : q11EdgeS005G035082F01AtanShifted.lo = N3.frac (535576553376169183756475968651382437753049221358816013945832046305558014538053183282874117829499354426952360963554416722111691983816290587251621135717632805406997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95fcdc7d8b005f2d : q11EdgeS005G035082F01AtanShifted.hi = N3.frac (535576553378879758618429272177972130105398275006757744674588553131385728013565172821856581746635141359089774683535897496005936325503074516729432749096095737214699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanShifted_exact : atanS q11EdgeS005G035082F01AtanReduced = q11EdgeS005G035082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082F01AtanReduced q11EdgeS005G035082F01AtanRatio q11EdgeS005G035082F01AtanIndex q11EdgeS005G035082F01AtanSeries q11EdgeS005G035082F01AtanShifted
    q11EdgeS005G035082F01AtanIndex_exact q11EdgeS005G035082F01AtanRatio_exact q11EdgeS005G035082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082F01AtanSeries.lo = N3.frac (-2039338282281426537028610804837092874893308378123307472098195098401028044938955758320848212051281329511051773095311302766896947793808657686115724251) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_841a869345fafac5
  have hBridge9 : q11EdgeS005G035082F01AtanSeries.hi = N3.frac (-2039338282253004099626632738827445906885000341884325179132916204203189562526171481224267393418707288044331093990209400189847371406573606820121334821) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_370445bc18133982
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-2039338282281426537028610804837092874893308378123307472098195098401028044938955758320848212051281329511051773095311302766896947793808657686115724251 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (535576553376169183756475968651382437753049221358816013945832046305558014538053183282874117829499354426952360963554416722111691983816290587251621135717632805406997 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G035082F01AtanSeries.lo) = N3.frac (535576553376169183756475968651382437753049221358816013945832046305558014538053183282874117829499354426952360963554416722111691983816290587251621135717632805406997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-2039338282253004099626632738827445906885000341884325179132916204203189562526171481224267393418707288044331093990209400189847371406573606820121334821 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (535576553378879758618429272177972130105398275006757744674588553131385728013565172821856581746635141359089774683535897496005936325503074516729432749096095737214699 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G035082F01AtanSeries.hi) = N3.frac (535576553378879758618429272177972130105398275006757744674588553131385728013565172821856581746635141359089774683535897496005936325503074516729432749096095737214699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G035082F01AtanShifted.lo = N3.frac (535576553376169183756475968651382437753049221358816013945832046305558014538053183282874117829499354426952360963554416722111691983816290587251621135717632805406997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a74d6a6fd872a6a3
  have hBridge21 : q11EdgeS005G035082F01AtanShifted.hi = N3.frac (535576553378879758618429272177972130105398275006757744674588553131385728013565172821856581746635141359089774683535897496005936325503074516729432749096095737214699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_95fcdc7d8b005f2d
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (535576553376169183756475968651382437753049221358816013945832046305558014538053183282874117829499354426952360963554416722111691983816290587251621135717632805406997 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (535576553376169183756475968651382437753049221358816013945832046305558014538053183282874117829499354426952360963554416722111691983816290587251621135717632805406997 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G035082F01AtanSeries.lo) = q11EdgeS005G035082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (535576553378879758618429272177972130105398275006757744674588553131385728013565172821856581746635141359089774683535897496005936325503074516729432749096095737214699 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (535576553378879758618429272177972130105398275006757744674588553131385728013565172821856581746635141359089774683535897496005936325503074516729432749096095737214699 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G035082F01AtanSeries.hi) = q11EdgeS005G035082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G035082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_39f11d71129b40b7 : q11EdgeS005G035082F01AtanPositive.lo = N3.frac (4145567004331450974619716266251820256807890778639344188129881589506144342536656716483918729884136921463715702392680064350618351186731984248921972382320538896533781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba0ae08a2f819f17 : q11EdgeS005G035082F01AtanPositive.hi = N3.frac (4145567004334161549496570112509057552307808434024417798055064233973915206160608190221399905914455660255043229223998040825019696387357595833802651425694384011376363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F01AtanPositive_exact : atanP q11EdgeS005G035082F01AtanMagnitude = q11EdgeS005G035082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082F01AtanMagnitude q11EdgeS005G035082F01AtanReduced q11EdgeS005G035082F01AtanShifted q11EdgeS005G035082F01AtanPositive
    q11EdgeS005G035082F01AtanReduced_exact q11EdgeS005G035082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F01AtanMagnitude = N3.frac (355190591098039958269) (64530070013750000000) := by simp only [q11EdgeS005G035082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 64530070013750000000 < (355190591098039958269 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082F01AtanShifted.lo = N3.frac (535576553376169183756475968651382437753049221358816013945832046305558014538053183282874117829499354426952360963554416722111691983816290587251621135717632805406997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a74d6a6fd872a6a3
  have hBridge24 : q11EdgeS005G035082F01AtanShifted.hi = N3.frac (535576553378879758618429272177972130105398275006757744674588553131385728013565172821856581746635141359089774683535897496005936325503074516729432749096095737214699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_95fcdc7d8b005f2d
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (535576553378879758618429272177972130105398275006757744674588553131385728013565172821856581746635141359089774683535897496005936325503074516729432749096095737214699 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4145567004331450974619716266251820256807890778639344188129881589506144342536656716483918729884136921463715702392680064350618351186731984248921972382320538896533781 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082F01AtanShifted.hi) = N3.frac (4145567004331450974619716266251820256807890778639344188129881589506144342536656716483918729884136921463715702392680064350618351186731984248921972382320538896533781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (535576553376169183756475968651382437753049221358816013945832046305558014538053183282874117829499354426952360963554416722111691983816290587251621135717632805406997 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4145567004334161549496570112509057552307808434024417798055064233973915206160608190221399905914455660255043229223998040825019696387357595833802651425694384011376363 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082F01AtanShifted.lo) = N3.frac (4145567004334161549496570112509057552307808434024417798055064233973915206160608190221399905914455660255043229223998040825019696387357595833802651425694384011376363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082F01AtanPositive.lo = N3.frac (4145567004331450974619716266251820256807890778639344188129881589506144342536656716483918729884136921463715702392680064350618351186731984248921972382320538896533781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_39f11d71129b40b7
  have hBridge46 : q11EdgeS005G035082F01AtanPositive.hi = N3.frac (4145567004334161549496570112509057552307808434024417798055064233973915206160608190221399905914455660255043229223998040825019696387357595833802651425694384011376363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ba0ae08a2f819f17
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (4145567004331450974619716266251820256807890778639344188129881589506144342536656716483918729884136921463715702392680064350618351186731984248921972382320538896533781 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4145567004331450974619716266251820256807890778639344188129881589506144342536656716483918729884136921463715702392680064350618351186731984248921972382320538896533781 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082F01AtanShifted.hi) = q11EdgeS005G035082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (4145567004334161549496570112509057552307808434024417798055064233973915206160608190221399905914455660255043229223998040825019696387357595833802651425694384011376363 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4145567004334161549496570112509057552307808434024417798055064233973915206160608190221399905914455660255043229223998040825019696387357595833802651425694384011376363 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082F01AtanShifted.lo) = q11EdgeS005G035082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082F01AtanValue_exact : atanI q11EdgeS005G035082F01AtanArgument = q11EdgeS005G035082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082F01AtanArgument q11EdgeS005G035082F01AtanMagnitude q11EdgeS005G035082F01AtanPositive q11EdgeS005G035082F01AtanValue
    q11EdgeS005G035082F01AtanMagnitude_exact q11EdgeS005G035082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F01AtanArgument = N3.frac (355190591098039958269) (64530070013750000000) := by simp only [q11EdgeS005G035082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 64530070013750000000 ≤ (355190591098039958269 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G035082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082F01AtanPositive.lo = N3.frac (4145567004331450974619716266251820256807890778639344188129881589506144342536656716483918729884136921463715702392680064350618351186731984248921972382320538896533781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_39f11d71129b40b7
  have hBridge10 : q11EdgeS005G035082F01AtanPositive.hi = N3.frac (4145567004334161549496570112509057552307808434024417798055064233973915206160608190221399905914455660255043229223998040825019696387357595833802651425694384011376363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ba0ae08a2f819f17
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1529507752630 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (4145567004331450974619716266251820256807890778639344188129881589506144342536656716483918729884136921463715702392680064350618351186731984248921972382320538896533781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2929920789312636147384990554935913239062376775346008183602609179329764454286790655045739482976847236613048728906443683448734525050066286950892326325380391481901056 rfl
  have hInt13 : (4145567004331450974619716266251820256807890778639344188129881589506144342536656716483918729884136921463715702392680064350618351186731984248921972382320538896533781 : Int) * 1099511627776 < ((1529507752630 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50187756816884482128729792490462600222850753042621846085287660369977968349799716792283139290451903488371442881321847631838960949010149656083673674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS005G035082F01AtanPositive.lo) = N3.frac (1529507752630) 1099511627776 := root129_rdn_cert (1529507752630 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1529507752632 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (4145567004334161549496570112509057552307808434024417798055064233973915206160608190221399905914455660255043229223998040825019696387357595833802651425694384011376363 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2930120838241418761812694203319918346180846189375417146777735772986213261982242642462267277277431914770372245938174809032112526298668456056103275450053384300658687 rfl
  have hInt17 : (4145567004334161549496570112509057552307808434024417798055064233973915206160608190221399905914455660255043229223998040825019696387357595833802651425694384011376363 : Int) * 1099511627776 ≤ (1529507752632 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 49987707888101867701026144106457493104381339013212882910161066713529160654347729375755344989867225331047925849590722048460959700407980550872724549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS005G035082F01AtanPositive.hi) = N3.frac (1529507752632) 1099511627776 := root129_rup_cert (1529507752632 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G035082F01AtanValue.lo = N3.frac (764753876315) (549755813888) := by simp only [q11EdgeS005G035082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G035082F01AtanValue.hi = N3.frac (191188469079) (137438953472) := by simp only [q11EdgeS005G035082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1529507752630 : Int) * 549755813888 = (764753876315 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G035082F01AtanPositive.lo) = q11EdgeS005G035082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1529507752632 : Int) * 137438953472 = (191188469079 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G035082F01AtanPositive.hi) = q11EdgeS005G035082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G035082F01 : EV := ⟨⟨((-309977309819 : Rat) / 549755813888), ((-619954619635 : Rat) / 1099511627776)⟩, ⟨((745344156249 : Rat) / 2199023255552), ((745344156251 : Rat) / 2199023255552)⟩, ⟨((764753876315 : Rat) / 549755813888), ((191188469079 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G035082F01AtU_exact : edge q11EdgeS005G035082F01U q11EdgeS005G035082Y = q11EdgeS005G035082F01 := by
  refine q11Edge082_exact q11EdgeS005G035082F01U q11EdgeS005G035082Y q11EdgeS005G035082F01LogArgument q11EdgeS005G035082F01AtanArgument q11EdgeS005G035082F01LogValue q11EdgeS005G035082F01AtanValue q11EdgeS005G035082F01
    q11EdgeS005G035082F01LogArgument_exact q11EdgeS005G035082F01AtanArgument_exact q11EdgeS005G035082F01LogValue_exact q11EdgeS005G035082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F01U = N3.frac (355190591098039958269) (257224193286442405000) := by simp only [q11EdgeS005G035082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (257224193286442405000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 257224193286442405000 ≤ (355190591098039958269 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G035082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082F01LogValue.lo = N3.frac (745344156249) (1099511627776) := by simp only [q11EdgeS005G035082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082F01LogValue.hi = N3.frac (745344156251) (1099511627776) := by simp only [q11EdgeS005G035082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (745344156249 : Int) * (2199023255552 : Int) = (745344156249 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.lo) = N3.frac (745344156249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (745344156251 : Int) * (2199023255552 : Int) = (745344156251 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.hi) = N3.frac (745344156251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082F01AtanValue.lo = N3.frac (764753876315) (549755813888) := by simp only [q11EdgeS005G035082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082F01AtanValue.hi = N3.frac (191188469079) (137438953472) := by simp only [q11EdgeS005G035082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((745344156249 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1453679099303 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.lo) - (1 : Rat)) = N3.frac (-1453679099303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (355190591098039958269 : Int) * (-1453679099303 : Int) * (565641982927489479507244482560000 : Int) = (-516333138548298896305183626986507 : Int) * 257224193286442405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.lo) - (1 : Rat))) = N3.frac (-516333138548298896305183626986507) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (764753876315 : Int) * (1767631196648404623460139008 : Int) = (616870264773670723116640625 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082F01AtanValue.lo) = N3.frac (616870264773670723116640625) (1767631196648404623460139008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-516333138548298896305183626986507 : Int) * 1767631196648404623460139008 + (616870264773670723116640625 : Int) * 565641982927489479507244482560000) * (565641982927489479507244482560000 : Int) = (-318934653820724264907858626986507 : Int) * 565641982927489479507244482560000 * 1767631196648404623460139008 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F01AtanValue.lo)) = N3.frac (-318934653820724264907858626986507) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((745344156251 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1453679099301 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.hi) - (1 : Rat)) = N3.frac (-1453679099301) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (355190591098039958269 : Int) * (-1453679099301 : Int) * (565641982927489479507244482560000 : Int) = (-516333138547588515122987547069969 : Int) * 257224193286442405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.hi) - (1 : Rat))) = N3.frac (-516333138547588515122987547069969) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (441907799162101155865034752 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (191188469079 : Int) * (441907799162101155865034752 : Int) = (154217566193619337247953125 : Int) * 51444838657288481 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082F01AtanValue.hi) = N3.frac (154217566193619337247953125) (441907799162101155865034752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (441907799162101155865034752 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-516333138547588515122987547069969 : Int) * 441907799162101155865034752 + (154217566193619337247953125 : Int) * 565641982927489479507244482560000) * (565641982927489479507244482560000 : Int) = (-318934653819755763445607547069969 : Int) * 565641982927489479507244482560000 * 441907799162101155865034752 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F01AtanValue.hi)) = N3.frac (-318934653819755763445607547069969) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (565641982927489479507244482560000 : Nat) := by decide +kernel
  have hInt79 : (-619954619638 : Int) * 565641982927489479507244482560000 ≤ (-318934653820724264907858626986507 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-318934653820724264907858626986507 : Int) * 1099511627776 < ((-619954619638 : Int)+1) * 565641982927489479507244482560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F01AtanValue.lo))) = N3.frac (-619954619638) 1099511627776 := root129_rdn_cert (-619954619638 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (565641982927489479507244482560000 : Nat) := by decide +kernel
  have hInt83 : ((-619954619635 : Int)-1) * 565641982927489479507244482560000 < (-318934653819755763445607547069969 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-318934653819755763445607547069969 : Int) * 1099511627776 ≤ (-619954619635 : Int) * 565641982927489479507244482560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F01AtanValue.hi))) = N3.frac (-619954619635) 1099511627776 := root129_rup_cert (-619954619635 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082F01.g.lo = N3.frac (-309977309819) (549755813888) := by simp only [q11EdgeS005G035082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-619954619638 : Int) * 549755813888 = (-309977309819 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F01AtanValue.lo))) = q11EdgeS005G035082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082F01.g.hi = N3.frac (-619954619635) (1099511627776) := by simp only [q11EdgeS005G035082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-619954619635 : Int) * 1099511627776 = (-619954619635 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F01AtanValue.hi))) = q11EdgeS005G035082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082F01.l.lo = N3.frac (745344156249) (2199023255552) := by simp only [q11EdgeS005G035082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (745344156249 : Int) * 2199023255552 = (745344156249 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.lo) = q11EdgeS005G035082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082F01.l.hi = N3.frac (745344156251) (2199023255552) := by simp only [q11EdgeS005G035082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (745344156251 : Int) * 2199023255552 = (745344156251 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F01LogValue.hi) = q11EdgeS005G035082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082F01.a.lo = N3.frac (764753876315) (549755813888) := by simp only [q11EdgeS005G035082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (764753876315 : Int) * 549755813888 = (764753876315 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082F01AtanValue.lo = q11EdgeS005G035082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082F01.a.hi = N3.frac (191188469079) (137438953472) := by simp only [q11EdgeS005G035082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (191188469079 : Int) * 137438953472 = (191188469079 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082F01AtanValue.hi = q11EdgeS005G035082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082F01_exact : edge (q11EdgeS005G035082X + frequencyEdge 1) q11EdgeS005G035082Y = q11EdgeS005G035082F01 := by
  rw [q11EdgeS005G035082F01U_exact]
  exact q11EdgeS005G035082F01AtU_exact

end Li2Lean.P0.Q11Data
end
