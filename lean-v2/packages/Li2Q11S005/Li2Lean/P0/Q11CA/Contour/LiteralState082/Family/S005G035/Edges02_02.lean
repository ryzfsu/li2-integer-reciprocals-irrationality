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

def q11EdgeS005G035082P02U : Rat := ((-159257795474844851731 : Rat) / 257224193286442405000)
def q11EdgeS005G035082P02LogArgument : Rat := ((29527175355486990258228682005435373696361 : Rat) / 66164285611861082016257581382184025000000)
def q11EdgeS005G035082P02AtanArgument : Rat := ((-159257795474844851731 : Rat) / 64530070013750000000)
theorem q11EdgeS005G035082P02U_exact : q11EdgeS005G035082X - pinnedEdge 2 = q11EdgeS005G035082P02U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 32 - (16 : Int) * 257224193286442405000) * (257224193286442405000 : Int) = (-159257795474844851731 : Int) * 257224193286442405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X - pinnedEdge 2) = N3.frac (-159257795474844851731) (257224193286442405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082P02U = N3.frac (-159257795474844851731) (257224193286442405000) := by simp only [q11EdgeS005G035082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-159257795474844851731 : Int) * 257224193286442405000 = (-159257795474844851731 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X - pinnedEdge 2) = q11EdgeS005G035082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082P02LogArgument_exact : q11EdgeS005G035082P02U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082P02LogArgument := by
  have hBridge1 : q11EdgeS005G035082P02U = N3.frac (-159257795474844851731) (257224193286442405000) := by simp only [q11EdgeS005G035082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-159257795474844851731 : Int) * (-159257795474844851731 : Int) * (66164285611861082016257581382184025000000 : Int) = (25363045419507513333039619505435373696361 : Int) * 257224193286442405000 * 257224193286442405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P02U * q11EdgeS005G035082P02U) = N3.frac (25363045419507513333039619505435373696361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02U ^ 2) = (q11EdgeS005G035082P02U * q11EdgeS005G035082P02U) := pow_two q11EdgeS005G035082P02U
  have hBridge8 : (q11EdgeS005G035082P02U ^ 2) = N3.frac (25363045419507513333039619505435373696361) (66164285611861082016257581382184025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((25363045419507513333039619505435373696361 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 66164285611861082016257581382184025000000) * (66164285611861082016257581382184025000000 : Int) = (29527175355486990258228682005435373696361 : Int) * 66164285611861082016257581382184025000000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082P02U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (29527175355486990258228682005435373696361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082P02LogArgument = N3.frac (29527175355486990258228682005435373696361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29527175355486990258228682005435373696361 : Int) * 66164285611861082016257581382184025000000 = (29527175355486990258228682005435373696361 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082P02U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082P02AtanArgument_exact : q11EdgeS005G035082P02U / q11EdgeS005G035082Y = q11EdgeS005G035082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G035082P02U = N3.frac (-159257795474844851731) (257224193286442405000) := by simp only [q11EdgeS005G035082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-159257795474844851731 : Int) * 51444838657288481 * (64530070013750000000 : Int) = (-159257795474844851731 : Int) * 257224193286442405000 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P02U / q11EdgeS005G035082Y) = N3.frac (-159257795474844851731) (64530070013750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082P02AtanArgument = N3.frac (-159257795474844851731) (64530070013750000000) := by simp only [q11EdgeS005G035082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-159257795474844851731 : Int) * 64530070013750000000 = (-159257795474844851731 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P02U / q11EdgeS005G035082Y) = q11EdgeS005G035082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082P02LogK : Int := -1
def q11EdgeS005G035082P02LogDown : Rat := ((981359424907 : Rat) / 1099511627776)
def q11EdgeS005G035082P02LogUp : Rat := ((245339856227 : Rat) / 274877906944)
def q11EdgeS005G035082P02LogY : Rat := ((-118152202869 : Rat) / 2080871052683)
theorem q11EdgeS005G035082P02LogK_exact : logRed q11EdgeS005G035082P02LogArgument = q11EdgeS005G035082P02LogK := by
  have hBridge1 : q11EdgeS005G035082P02LogArgument = N3.frac (29527175355486990258228682005435373696361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66164285611861082016257581382184025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-9597656763239583982810706757534919342759 : Int) * 29527175355486990258228682005435373696361 + (4283152030272175446326634221608420963782 : Int) * 66164285611861082016257581382184025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082P02LogArgument.num = (29527175355486990258228682005435373696361 : Int) ∧ q11EdgeS005G035082P02LogArgument.den = (66164285611861082016257581382184025000000 : Nat) := N3.canonical hInt2 (-9597656763239583982810706757534919342759) (4283152030272175446326634221608420963782) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 29527175355486990258228682005435373696361 := by decide +kernel
  have hInt6 : (29527175355486990258228682005435373696361 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 29527175355486990258228682005435373696361 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 66164285611861082016257581382184025000000 := by decide +kernel
  have hInt9 : (66164285611861082016257581382184025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 66164285611861082016257581382184025000000 = 135 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33082142805930541008128790691092012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29527175355486990258228682005435373696361 : Int) * 2 * (33082142805930541008128790691092012500000 : Int) = (29527175355486990258228682005435373696361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082P02LogArgument / pow2z (-1 : Int)) = N3.frac (29527175355486990258228682005435373696361) (33082142805930541008128790691092012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (33082142805930541008128790691092012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (29527175355486990258228682005435373696361 : Int) * 3 ≤ (4 : Int) * 33082142805930541008128790691092012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (33082142805930541008128790691092012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 33082142805930541008128790691092012500000 ≤ (29527175355486990258228682005435373696361 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (134 : Int) - 135 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 29527175355486990258228682005435373696361 : Int) - (Nat.log2 66164285611861082016257581382184025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G035082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G035082P02LogDown_exact : rdn (q11EdgeS005G035082P02LogArgument / pow2z q11EdgeS005G035082P02LogK) = q11EdgeS005G035082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G035082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G035082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G035082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G035082P02LogArgument = N3.frac (29527175355486990258228682005435373696361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33082142805930541008128790691092012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (29527175355486990258228682005435373696361 : Int) * 2 * (33082142805930541008128790691092012500000 : Int) = (29527175355486990258228682005435373696361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P02LogArgument / pow2z q11EdgeS005G035082P02LogK) = N3.frac (29527175355486990258228682005435373696361) (33082142805930541008128790691092012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (33082142805930541008128790691092012500000 : Nat) := by decide +kernel
  have hInt18 : (981359424907 : Int) * 33082142805930541008128790691092012500000 ≤ (29527175355486990258228682005435373696361 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (29527175355486990258228682005435373696361 : Int) * 1099511627776 < ((981359424907 : Int)+1) * 33082142805930541008128790691092012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G035082P02LogArgument / pow2z q11EdgeS005G035082P02LogK)) = N3.frac (981359424907) 1099511627776 := root129_rdn_cert (981359424907 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P02LogDown = N3.frac (981359424907) (1099511627776) := by simp only [q11EdgeS005G035082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (981359424907 : Int) * 1099511627776 = (981359424907 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G035082P02LogArgument / pow2z q11EdgeS005G035082P02LogK)) = q11EdgeS005G035082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G035082P02LogUp_exact : rup (q11EdgeS005G035082P02LogArgument / pow2z q11EdgeS005G035082P02LogK) = q11EdgeS005G035082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G035082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G035082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G035082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G035082P02LogArgument = N3.frac (29527175355486990258228682005435373696361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33082142805930541008128790691092012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29527175355486990258228682005435373696361 : Int) * 2 * (33082142805930541008128790691092012500000 : Int) = (29527175355486990258228682005435373696361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082P02LogArgument / pow2z q11EdgeS005G035082P02LogK) = N3.frac (29527175355486990258228682005435373696361) (33082142805930541008128790691092012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (33082142805930541008128790691092012500000 : Nat) := by decide +kernel
  have hInt25 : ((981359424908 : Int)-1) * 33082142805930541008128790691092012500000 < (29527175355486990258228682005435373696361 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (29527175355486990258228682005435373696361 : Int) * 1099511627776 ≤ (981359424908 : Int) * 33082142805930541008128790691092012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G035082P02LogArgument / pow2z q11EdgeS005G035082P02LogK)) = N3.frac (981359424908) 1099511627776 := root129_rup_cert (981359424908 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G035082P02LogUp = N3.frac (245339856227) (274877906944) := by simp only [q11EdgeS005G035082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (981359424908 : Int) * 274877906944 = (245339856227 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G035082P02LogArgument / pow2z q11EdgeS005G035082P02LogK)) = q11EdgeS005G035082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G035082P02LogY_exact : logCoordinate q11EdgeS005G035082P02LogDown = q11EdgeS005G035082P02LogY := by
  have hBridge1 : q11EdgeS005G035082P02LogDown = N3.frac (981359424907) (1099511627776) := by simp only [q11EdgeS005G035082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((981359424907 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-118152202869 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082P02LogDown - (1 : Rat)) = N3.frac (-118152202869) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((981359424907 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2080871052683 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P02LogDown + (1 : Rat)) = N3.frac (2080871052683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-118152202869 : Int) * 1099511627776 * (2080871052683 : Int) = (-118152202869 : Int) * 1099511627776 * (2080871052683 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082P02LogDown - (1 : Rat)) / (q11EdgeS005G035082P02LogDown + (1 : Rat))) = N3.frac (-118152202869) (2080871052683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082P02LogDown = ((q11EdgeS005G035082P02LogDown - (1 : Rat)) / (q11EdgeS005G035082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082P02LogDown = N3.frac (-118152202869) (2080871052683) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-118152202869 : Int) * 2080871052683 = (-118152202869 : Int) * 2080871052683 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082P02LogDown = q11EdgeS005G035082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082P02LogH0 : Rat := ((586650965612405306239072726716175053183004652403544884388264030825284832371991775327821701749593387062547085608394144215633708 : Rat) / 586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865)
def q11EdgeS005G035082P02LogH1 : Rat := ((135601127085936670718017508370944104628614722761647692948137196836854131543708982595982883036031052289 : Rat) / 406016173498369807492627535230159162701960788473791937978329772390401163552917587919249677708903240355)
def q11EdgeS005G035082P02LogH2 : Rat := ((6265607858036247583581944792095506339548062284184360415704084456258156213088 : Rat) / 31255880784559220179896370104880612930077194408052707188179014801871761105065)
def q11EdgeS005G035082P02LogH3 : Rat := ((206758739346714176678250282829298876747876166971015 : Rat) / 1443681529040124444045770121451130733135728494800317)
def q11EdgeS005G035082P02LogH4 : Rat := ((47755907204219798162963828 : Rat) / 428672409451511599588350411)
def q11EdgeS005G035082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P02LogP1 : Rat := ((13959943042797331831161 : Rat) / 4330024337894056561498489)
def q11EdgeS005G035082P02LogP2 : Rat := ((194880009758145627661797979512506553410607921 : Rat) / 18749110766754862909685326252612087443321149283121)
def q11EdgeS005G035082P02LogP3 : Rat := ((2720513836403501192737175235344561490074174228085928545573141226281 : Rat) / 81184105933920052415315247025663929688512193267669369319945492991874704169)
def q11EdgeS005G035082P02LogP4 : Rat := ((37978218203334935058868471149859803170097940920927283240877659847203627621011490787942241 : Rat) / 351529154544043123370240290242562045629403280063889123790761707697317024721140768761255132215500641)
def q11EdgeS005G035082P02LogP5 : Rat := ((530173762985484510134869841429153713974464508927667123860651843009786955739845725703484434814809591755631971801 : Rat) / 1522129794655027809748752052923838566971435275851540709503400072074502668030653668096387031211071238400320140588728300031449)
def q11EdgeS005G035082P02LogP6 : Rat := ((7401195534062896051530789091163194559091384819094537369128360333772623480464904231752340942955101888313048380772175047552888445090961 : Rat) / 6590859056289953065987577548690054694778141894473080642468908128844219192729884634568833928479340768119385048672032103769544161225741066341265980561)
theorem q11EdgeS005G035082P02LogH6_exact : hsum (q11EdgeS005G035082P02LogY ^ 2) 6 0 = q11EdgeS005G035082P02LogH6 := by
  have hBridge1 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge8 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082P02LogH5_exact : hsum (q11EdgeS005G035082P02LogY ^ 2) 5 1 = q11EdgeS005G035082P02LogH5 := by
  have hBridge1 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge8 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13959943042797331831161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4330024337894056561498489 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH6)) = q11EdgeS005G035082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P02LogY ^ 2) 5 0 q11EdgeS005G035082P02LogH6 q11EdgeS005G035082P02LogH5 q11EdgeS005G035082P02LogH6_exact hBridge32
theorem q11EdgeS005G035082P02LogH4_exact : hsum (q11EdgeS005G035082P02LogY ^ 2) 4 2 = q11EdgeS005G035082P02LogH4 := by
  have hBridge1 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge8 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P02LogH4 = N3.frac (47755907204219798162963828) (428672409451511599588350411) := by simp only [q11EdgeS005G035082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47630267716834622176483379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13959943042797331831161 : Int) * (1 : Int) * (47630267716834622176483379 : Int) = (13959943042797331831161 : Int) * 4330024337894056561498489 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH5) = N3.frac (13959943042797331831161) (47630267716834622176483379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47630267716834622176483379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (428672409451511599588350411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47630267716834622176483379 + (13959943042797331831161 : Int) * 9) * (428672409451511599588350411 : Int) = (47755907204219798162963828 : Int) * 9 * 47630267716834622176483379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH5)) = N3.frac (47755907204219798162963828) (428672409451511599588350411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (428672409451511599588350411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (428672409451511599588350411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47755907204219798162963828 : Int) * 428672409451511599588350411 = (47755907204219798162963828 : Int) * 428672409451511599588350411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH5)) = q11EdgeS005G035082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P02LogY ^ 2) 4 1 q11EdgeS005G035082P02LogH5 q11EdgeS005G035082P02LogH4 q11EdgeS005G035082P02LogH5_exact hBridge32
theorem q11EdgeS005G035082P02LogH3_exact : hsum (q11EdgeS005G035082P02LogY ^ 2) 3 3 = q11EdgeS005G035082P02LogH3 := by
  have hBridge1 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge8 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P02LogH3 = N3.frac (206758739346714176678250282829298876747876166971015) (1443681529040124444045770121451130733135728494800317) := by simp only [q11EdgeS005G035082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P02LogH4 = N3.frac (47755907204219798162963828) (428672409451511599588350411) := by simp only [q11EdgeS005G035082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (428672409451511599588350411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (206240218434303492006538588778732961876532642114331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13959943042797331831161 : Int) * (47755907204219798162963828 : Int) * (206240218434303492006538588778732961876532642114331 : Int) = (74074416058669238815956292937987838763360693812 : Int) * 4330024337894056561498489 * 428672409451511599588350411 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH4) = N3.frac (74074416058669238815956292937987838763360693812) (206240218434303492006538588778732961876532642114331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (206240218434303492006538588778732961876532642114331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1443681529040124444045770121451130733135728494800317 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 206240218434303492006538588778732961876532642114331 + (74074416058669238815956292937987838763360693812 : Int) * 7) * (1443681529040124444045770121451130733135728494800317 : Int) = (206758739346714176678250282829298876747876166971015 : Int) * 7 * 206240218434303492006538588778732961876532642114331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH4)) = N3.frac (206758739346714176678250282829298876747876166971015) (1443681529040124444045770121451130733135728494800317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1443681529040124444045770121451130733135728494800317 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1443681529040124444045770121451130733135728494800317 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (206758739346714176678250282829298876747876166971015 : Int) * 1443681529040124444045770121451130733135728494800317 = (206758739346714176678250282829298876747876166971015 : Int) * 1443681529040124444045770121451130733135728494800317 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH4)) = q11EdgeS005G035082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P02LogY ^ 2) 3 2 q11EdgeS005G035082P02LogH4 q11EdgeS005G035082P02LogH3 q11EdgeS005G035082P02LogH4_exact hBridge32
theorem q11EdgeS005G035082P02LogH2_exact : hsum (q11EdgeS005G035082P02LogY ^ 2) 2 4 = q11EdgeS005G035082P02LogH2 := by
  have hBridge1 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge8 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P02LogH2 = N3.frac (6265607858036247583581944792095506339548062284184360415704084456258156213088) (31255880784559220179896370104880612930077194408052707188179014801871761105065) := by simp only [q11EdgeS005G035082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P02LogH3 = N3.frac (206758739346714176678250282829298876747876166971015) (1443681529040124444045770121451130733135728494800317) := by simp only [q11EdgeS005G035082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1443681529040124444045770121451130733135728494800317 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6251176156911844035979274020976122586015438881610541437635802960374352221013 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13959943042797331831161 : Int) * (206758739346714176678250282829298876747876166971015 : Int) * (6251176156911844035979274020976122586015438881610541437635802960374352221013 : Int) = (2886340224880709520534154223876750706524680514763795613656299176760798415 : Int) * 4330024337894056561498489 * 1443681529040124444045770121451130733135728494800317 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH3) = N3.frac (2886340224880709520534154223876750706524680514763795613656299176760798415) (6251176156911844035979274020976122586015438881610541437635802960374352221013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6251176156911844035979274020976122586015438881610541437635802960374352221013 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31255880784559220179896370104880612930077194408052707188179014801871761105065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6251176156911844035979274020976122586015438881610541437635802960374352221013 + (2886340224880709520534154223876750706524680514763795613656299176760798415 : Int) * 5) * (31255880784559220179896370104880612930077194408052707188179014801871761105065 : Int) = (6265607858036247583581944792095506339548062284184360415704084456258156213088 : Int) * 5 * 6251176156911844035979274020976122586015438881610541437635802960374352221013 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH3)) = N3.frac (6265607858036247583581944792095506339548062284184360415704084456258156213088) (31255880784559220179896370104880612930077194408052707188179014801871761105065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31255880784559220179896370104880612930077194408052707188179014801871761105065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31255880784559220179896370104880612930077194408052707188179014801871761105065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6265607858036247583581944792095506339548062284184360415704084456258156213088 : Int) * 31255880784559220179896370104880612930077194408052707188179014801871761105065 = (6265607858036247583581944792095506339548062284184360415704084456258156213088 : Int) * 31255880784559220179896370104880612930077194408052707188179014801871761105065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH3)) = q11EdgeS005G035082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P02LogY ^ 2) 2 3 q11EdgeS005G035082P02LogH3 q11EdgeS005G035082P02LogH2 q11EdgeS005G035082P02LogH3_exact hBridge32
theorem q11EdgeS005G035082P02LogH1_exact : hsum (q11EdgeS005G035082P02LogY ^ 2) 1 5 = q11EdgeS005G035082P02LogH1 := by
  have hBridge1 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge8 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P02LogH1 = N3.frac (135601127085936670718017508370944104628614722761647692948137196836854131543708982595982883036031052289) (406016173498369807492627535230159162701960788473791937978329772390401163552917587919249677708903240355) := by simp only [q11EdgeS005G035082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P02LogH2 = N3.frac (6265607858036247583581944792095506339548062284184360415704084456258156213088) (31255880784559220179896370104880612930077194408052707188179014801871761105065) := by simp only [q11EdgeS005G035082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31255880784559220179896370104880612930077194408052707188179014801871761105065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (135338724499456602497542511743386387567320262824597312659443257463467054517639195973083225902967746785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13959943042797331831161 : Int) * (6265607858036247583581944792095506339548062284184360415704084456258156213088 : Int) * (135338724499456602497542511743386387567320262824597312659443257463467054517639195973083225902967746785 : Int) = (87467528826689406824998875852572353764819979016793429564646457795692342023262207633219044354435168 : Int) * 4330024337894056561498489 * 31255880784559220179896370104880612930077194408052707188179014801871761105065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH2) = N3.frac (87467528826689406824998875852572353764819979016793429564646457795692342023262207633219044354435168) (135338724499456602497542511743386387567320262824597312659443257463467054517639195973083225902967746785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (135338724499456602497542511743386387567320262824597312659443257463467054517639195973083225902967746785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (406016173498369807492627535230159162701960788473791937978329772390401163552917587919249677708903240355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 135338724499456602497542511743386387567320262824597312659443257463467054517639195973083225902967746785 + (87467528826689406824998875852572353764819979016793429564646457795692342023262207633219044354435168 : Int) * 3) * (406016173498369807492627535230159162701960788473791937978329772390401163552917587919249677708903240355 : Int) = (135601127085936670718017508370944104628614722761647692948137196836854131543708982595982883036031052289 : Int) * 3 * 135338724499456602497542511743386387567320262824597312659443257463467054517639195973083225902967746785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH2)) = N3.frac (135601127085936670718017508370944104628614722761647692948137196836854131543708982595982883036031052289) (406016173498369807492627535230159162701960788473791937978329772390401163552917587919249677708903240355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (406016173498369807492627535230159162701960788473791937978329772390401163552917587919249677708903240355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (406016173498369807492627535230159162701960788473791937978329772390401163552917587919249677708903240355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (135601127085936670718017508370944104628614722761647692948137196836854131543708982595982883036031052289 : Int) * 406016173498369807492627535230159162701960788473791937978329772390401163552917587919249677708903240355 = (135601127085936670718017508370944104628614722761647692948137196836854131543708982595982883036031052289 : Int) * 406016173498369807492627535230159162701960788473791937978329772390401163552917587919249677708903240355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH2)) = q11EdgeS005G035082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P02LogY ^ 2) 1 4 q11EdgeS005G035082P02LogH2 q11EdgeS005G035082P02LogH1 q11EdgeS005G035082P02LogH2_exact hBridge32
theorem q11EdgeS005G035082P02LogH0_exact : hsum (q11EdgeS005G035082P02LogY ^ 2) 0 6 = q11EdgeS005G035082P02LogH0 := by
  have hBridge1 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge8 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P02LogH0 = N3.frac (586650965612405306239072726716175053183004652403544884388264030825284832371991775327821701749593387062547085608394144215633708) (586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865) := by simp only [q11EdgeS005G035082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P02LogH1 = N3.frac (135601127085936670718017508370944104628614722761647692948137196836854131543708982595982883036031052289) (406016173498369807492627535230159162701960788473791937978329772390401163552917587919249677708903240355) := by simp only [q11EdgeS005G035082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (406016173498369807492627535230159162701960788473791937978329772390401163552917587919249677708903240355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13959943042797331831161 : Int) * (135601127085936670718017508370944104628614722761647692948137196836854131543708982595982883036031052289 : Int) * (586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 : Int) = (630994670219599485803186340497204899002071200701711229455003076601305180190113110712694733330960278423831481733748703525843 : Int) * 4330024337894056561498489 * 406016173498369807492627535230159162701960788473791937978329772390401163552917587919249677708903240355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH1) = N3.frac (630994670219599485803186340497204899002071200701711229455003076601305180190113110712694733330960278423831481733748703525843) (586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 + (630994670219599485803186340497204899002071200701711229455003076601305180190113110712694733330960278423831481733748703525843 : Int) * 1) * (586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 : Int) = (586650965612405306239072726716175053183004652403544884388264030825284832371991775327821701749593387062547085608394144215633708 : Int) * 1 * 586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH1)) = N3.frac (586650965612405306239072726716175053183004652403544884388264030825284832371991775327821701749593387062547085608394144215633708) (586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (586650965612405306239072726716175053183004652403544884388264030825284832371991775327821701749593387062547085608394144215633708 : Int) * 586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 = (586650965612405306239072726716175053183004652403544884388264030825284832371991775327821701749593387062547085608394144215633708 : Int) * 586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P02LogY ^ 2) * q11EdgeS005G035082P02LogH1)) = q11EdgeS005G035082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P02LogY ^ 2) 0 5 q11EdgeS005G035082P02LogH1 q11EdgeS005G035082P02LogH0 q11EdgeS005G035082P02LogH1_exact hBridge32
theorem q11EdgeS005G035082P02LogP0_exact : (q11EdgeS005G035082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P02LogP0 := by
  have hBridge1 : q11EdgeS005G035082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082P02LogP1_exact : (q11EdgeS005G035082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P02LogP1 := by
  have hBridge1 : q11EdgeS005G035082P02LogP1 = N3.frac (13959943042797331831161) (4330024337894056561498489) := by simp only [q11EdgeS005G035082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge10 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (13959943042797331831161 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 1 * 4330024337894056561498489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P02LogP0 * (q11EdgeS005G035082P02LogY ^ 2)) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13959943042797331831161 : Int) * 4330024337894056561498489 = (13959943042797331831161 : Int) * 4330024337894056561498489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P02LogP0 * (q11EdgeS005G035082P02LogY ^ 2)) = q11EdgeS005G035082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P02LogY ^ 2) 0 q11EdgeS005G035082P02LogP0 q11EdgeS005G035082P02LogP1 q11EdgeS005G035082P02LogP0_exact hBridge19
theorem q11EdgeS005G035082P02LogP2_exact : (q11EdgeS005G035082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P02LogP2 := by
  have hBridge1 : q11EdgeS005G035082P02LogP2 = N3.frac (194880009758145627661797979512506553410607921) (18749110766754862909685326252612087443321149283121) := by simp only [q11EdgeS005G035082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P02LogP1 = N3.frac (13959943042797331831161) (4330024337894056561498489) := by simp only [q11EdgeS005G035082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge10 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge9.trans hBridge8
  have hInt11 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18749110766754862909685326252612087443321149283121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13959943042797331831161 : Int) * (13959943042797331831161 : Int) * (18749110766754862909685326252612087443321149283121 : Int) = (194880009758145627661797979512506553410607921 : Int) * 4330024337894056561498489 * 4330024337894056561498489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P02LogP1 * (q11EdgeS005G035082P02LogY ^ 2)) = N3.frac (194880009758145627661797979512506553410607921) (18749110766754862909685326252612087443321149283121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18749110766754862909685326252612087443321149283121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18749110766754862909685326252612087443321149283121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (194880009758145627661797979512506553410607921 : Int) * 18749110766754862909685326252612087443321149283121 = (194880009758145627661797979512506553410607921 : Int) * 18749110766754862909685326252612087443321149283121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P02LogP1 * (q11EdgeS005G035082P02LogY ^ 2)) = q11EdgeS005G035082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P02LogY ^ 2) 1 q11EdgeS005G035082P02LogP1 q11EdgeS005G035082P02LogP2 q11EdgeS005G035082P02LogP1_exact hBridge19
theorem q11EdgeS005G035082P02LogP3_exact : (q11EdgeS005G035082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P02LogP3 := by
  have hBridge1 : q11EdgeS005G035082P02LogP3 = N3.frac (2720513836403501192737175235344561490074174228085928545573141226281) (81184105933920052415315247025663929688512193267669369319945492991874704169) := by simp only [q11EdgeS005G035082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P02LogP2 = N3.frac (194880009758145627661797979512506553410607921) (18749110766754862909685326252612087443321149283121) := by simp only [q11EdgeS005G035082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge10 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge9.trans hBridge8
  have hInt11 : (18749110766754862909685326252612087443321149283121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (81184105933920052415315247025663929688512193267669369319945492991874704169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (194880009758145627661797979512506553410607921 : Int) * (13959943042797331831161 : Int) * (81184105933920052415315247025663929688512193267669369319945492991874704169 : Int) = (2720513836403501192737175235344561490074174228085928545573141226281 : Int) * 18749110766754862909685326252612087443321149283121 * 4330024337894056561498489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P02LogP2 * (q11EdgeS005G035082P02LogY ^ 2)) = N3.frac (2720513836403501192737175235344561490074174228085928545573141226281) (81184105933920052415315247025663929688512193267669369319945492991874704169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81184105933920052415315247025663929688512193267669369319945492991874704169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (81184105933920052415315247025663929688512193267669369319945492991874704169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2720513836403501192737175235344561490074174228085928545573141226281 : Int) * 81184105933920052415315247025663929688512193267669369319945492991874704169 = (2720513836403501192737175235344561490074174228085928545573141226281 : Int) * 81184105933920052415315247025663929688512193267669369319945492991874704169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P02LogP2 * (q11EdgeS005G035082P02LogY ^ 2)) = q11EdgeS005G035082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P02LogY ^ 2) 2 q11EdgeS005G035082P02LogP2 q11EdgeS005G035082P02LogP3 q11EdgeS005G035082P02LogP2_exact hBridge19
theorem q11EdgeS005G035082P02LogP4_exact : (q11EdgeS005G035082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P02LogP4 := by
  have hBridge1 : q11EdgeS005G035082P02LogP4 = N3.frac (37978218203334935058868471149859803170097940920927283240877659847203627621011490787942241) (351529154544043123370240290242562045629403280063889123790761707697317024721140768761255132215500641) := by simp only [q11EdgeS005G035082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P02LogP3 = N3.frac (2720513836403501192737175235344561490074174228085928545573141226281) (81184105933920052415315247025663929688512193267669369319945492991874704169) := by simp only [q11EdgeS005G035082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge10 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge9.trans hBridge8
  have hInt11 : (81184105933920052415315247025663929688512193267669369319945492991874704169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (351529154544043123370240290242562045629403280063889123790761707697317024721140768761255132215500641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2720513836403501192737175235344561490074174228085928545573141226281 : Int) * (13959943042797331831161 : Int) * (351529154544043123370240290242562045629403280063889123790761707697317024721140768761255132215500641 : Int) = (37978218203334935058868471149859803170097940920927283240877659847203627621011490787942241 : Int) * 81184105933920052415315247025663929688512193267669369319945492991874704169 * 4330024337894056561498489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P02LogP3 * (q11EdgeS005G035082P02LogY ^ 2)) = N3.frac (37978218203334935058868471149859803170097940920927283240877659847203627621011490787942241) (351529154544043123370240290242562045629403280063889123790761707697317024721140768761255132215500641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (351529154544043123370240290242562045629403280063889123790761707697317024721140768761255132215500641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (351529154544043123370240290242562045629403280063889123790761707697317024721140768761255132215500641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37978218203334935058868471149859803170097940920927283240877659847203627621011490787942241 : Int) * 351529154544043123370240290242562045629403280063889123790761707697317024721140768761255132215500641 = (37978218203334935058868471149859803170097940920927283240877659847203627621011490787942241 : Int) * 351529154544043123370240290242562045629403280063889123790761707697317024721140768761255132215500641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P02LogP3 * (q11EdgeS005G035082P02LogY ^ 2)) = q11EdgeS005G035082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P02LogY ^ 2) 3 q11EdgeS005G035082P02LogP3 q11EdgeS005G035082P02LogP4 q11EdgeS005G035082P02LogP3_exact hBridge19
theorem q11EdgeS005G035082P02LogP5_exact : (q11EdgeS005G035082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P02LogP5 := by
  have hBridge1 : q11EdgeS005G035082P02LogP5 = N3.frac (530173762985484510134869841429153713974464508927667123860651843009786955739845725703484434814809591755631971801) (1522129794655027809748752052923838566971435275851540709503400072074502668030653668096387031211071238400320140588728300031449) := by simp only [q11EdgeS005G035082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P02LogP4 = N3.frac (37978218203334935058868471149859803170097940920927283240877659847203627621011490787942241) (351529154544043123370240290242562045629403280063889123790761707697317024721140768761255132215500641) := by simp only [q11EdgeS005G035082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge10 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge9.trans hBridge8
  have hInt11 : (351529154544043123370240290242562045629403280063889123790761707697317024721140768761255132215500641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1522129794655027809748752052923838566971435275851540709503400072074502668030653668096387031211071238400320140588728300031449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37978218203334935058868471149859803170097940920927283240877659847203627621011490787942241 : Int) * (13959943042797331831161 : Int) * (1522129794655027809748752052923838566971435275851540709503400072074502668030653668096387031211071238400320140588728300031449 : Int) = (530173762985484510134869841429153713974464508927667123860651843009786955739845725703484434814809591755631971801 : Int) * 351529154544043123370240290242562045629403280063889123790761707697317024721140768761255132215500641 * 4330024337894056561498489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P02LogP4 * (q11EdgeS005G035082P02LogY ^ 2)) = N3.frac (530173762985484510134869841429153713974464508927667123860651843009786955739845725703484434814809591755631971801) (1522129794655027809748752052923838566971435275851540709503400072074502668030653668096387031211071238400320140588728300031449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1522129794655027809748752052923838566971435275851540709503400072074502668030653668096387031211071238400320140588728300031449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1522129794655027809748752052923838566971435275851540709503400072074502668030653668096387031211071238400320140588728300031449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (530173762985484510134869841429153713974464508927667123860651843009786955739845725703484434814809591755631971801 : Int) * 1522129794655027809748752052923838566971435275851540709503400072074502668030653668096387031211071238400320140588728300031449 = (530173762985484510134869841429153713974464508927667123860651843009786955739845725703484434814809591755631971801 : Int) * 1522129794655027809748752052923838566971435275851540709503400072074502668030653668096387031211071238400320140588728300031449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P02LogP4 * (q11EdgeS005G035082P02LogY ^ 2)) = q11EdgeS005G035082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P02LogY ^ 2) 4 q11EdgeS005G035082P02LogP4 q11EdgeS005G035082P02LogP5 q11EdgeS005G035082P02LogP4_exact hBridge19
theorem q11EdgeS005G035082P02LogP6_exact : (q11EdgeS005G035082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P02LogP6 := by
  have hBridge1 : q11EdgeS005G035082P02LogP6 = N3.frac (7401195534062896051530789091163194559091384819094537369128360333772623480464904231752340942955101888313048380772175047552888445090961) (6590859056289953065987577548690054694778141894473080642468908128844219192729884634568833928479340768119385048672032103769544161225741066341265980561) := by simp only [q11EdgeS005G035082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P02LogP5 = N3.frac (530173762985484510134869841429153713974464508927667123860651843009786955739845725703484434814809591755631971801) (1522129794655027809748752052923838566971435275851540709503400072074502668030653668096387031211071238400320140588728300031449) := by simp only [q11EdgeS005G035082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge10 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge9.trans hBridge8
  have hInt11 : (1522129794655027809748752052923838566971435275851540709503400072074502668030653668096387031211071238400320140588728300031449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6590859056289953065987577548690054694778141894473080642468908128844219192729884634568833928479340768119385048672032103769544161225741066341265980561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (530173762985484510134869841429153713974464508927667123860651843009786955739845725703484434814809591755631971801 : Int) * (13959943042797331831161 : Int) * (6590859056289953065987577548690054694778141894473080642468908128844219192729884634568833928479340768119385048672032103769544161225741066341265980561 : Int) = (7401195534062896051530789091163194559091384819094537369128360333772623480464904231752340942955101888313048380772175047552888445090961 : Int) * 1522129794655027809748752052923838566971435275851540709503400072074502668030653668096387031211071238400320140588728300031449 * 4330024337894056561498489 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P02LogP5 * (q11EdgeS005G035082P02LogY ^ 2)) = N3.frac (7401195534062896051530789091163194559091384819094537369128360333772623480464904231752340942955101888313048380772175047552888445090961) (6590859056289953065987577548690054694778141894473080642468908128844219192729884634568833928479340768119385048672032103769544161225741066341265980561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6590859056289953065987577548690054694778141894473080642468908128844219192729884634568833928479340768119385048672032103769544161225741066341265980561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6590859056289953065987577548690054694778141894473080642468908128844219192729884634568833928479340768119385048672032103769544161225741066341265980561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7401195534062896051530789091163194559091384819094537369128360333772623480464904231752340942955101888313048380772175047552888445090961 : Int) * 6590859056289953065987577548690054694778141894473080642468908128844219192729884634568833928479340768119385048672032103769544161225741066341265980561 = (7401195534062896051530789091163194559091384819094537369128360333772623480464904231752340942955101888313048380772175047552888445090961 : Int) * 6590859056289953065987577548690054694778141894473080642468908128844219192729884634568833928479340768119385048672032103769544161225741066341265980561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P02LogP5 * (q11EdgeS005G035082P02LogY ^ 2)) = q11EdgeS005G035082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P02LogY ^ 2) 5 q11EdgeS005G035082P02LogP5 q11EdgeS005G035082P02LogP6 q11EdgeS005G035082P02LogP5_exact hBridge19
def q11EdgeS005G035082P02LogPositive : QI := ⟨((-887118732777 : Rat) / 1099511627776), ((-443559366387 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082P02LogPositive_exact : logPos q11EdgeS005G035082P02LogArgument q11EdgeS005G035082P02LogK = q11EdgeS005G035082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082P02LogArgument q11EdgeS005G035082P02LogK q11EdgeS005G035082P02LogDown q11EdgeS005G035082P02LogUp q11EdgeS005G035082P02LogY q11EdgeS005G035082P02LogH0 q11EdgeS005G035082P02LogP6 q11EdgeS005G035082P02LogPositive
    q11EdgeS005G035082P02LogDown_exact q11EdgeS005G035082P02LogUp_exact q11EdgeS005G035082P02LogY_exact q11EdgeS005G035082P02LogH0_exact q11EdgeS005G035082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P02LogDown = N3.frac (981359424907) (1099511627776) := by simp only [q11EdgeS005G035082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P02LogUp = N3.frac (245339856227) (274877906944) := by simp only [q11EdgeS005G035082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P02LogY = N3.frac (-118152202869) (2080871052683) := by simp only [q11EdgeS005G035082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082P02LogH0 = N3.frac (586650965612405306239072726716175053183004652403544884388264030825284832371991775327821701749593387062547085608394144215633708) (586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865) := by simp only [q11EdgeS005G035082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P02LogP6 = N3.frac (7401195534062896051530789091163194559091384819094537369128360333772623480464904231752340942955101888313048380772175047552888445090961) (6590859056289953065987577548690054694778141894473080642468908128844219192729884634568833928479340768119385048672032103769544161225741066341265980561) := by simp only [q11EdgeS005G035082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (981359424907 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2080871052683 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-118152202869 : Int) * 1 < (0 : Int) * 2080871052683 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G035082P02LogY) = N3.frac (118152202869) (2080871052683) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-118152202869) (2080871052683))
  have hInt18 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-118152202869 : Int) * (586650965612405306239072726716175053183004652403544884388264030825284832371991775327821701749593387062547085608394144215633708 : Int) * (1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795 : Int) = (-69314103902331654565810992221414511067395229873754463634989322732804723009124230712132258684978770106474903250667695216677196749010708252 : Int) * 2080871052683 * 586019970942185706753269540375677848284002581202843173158809027748683527191801662217109007016262426784123254126660395512107865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogH0) = N3.frac (-69314103902331654565810992221414511067395229873754463634989322732804723009124230712132258684978770106474903250667695216677196749010708252) (1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-69314103902331654565810992221414511067395229873754463634989322732804723009124230712132258684978770106474903250667695216677196749010708252 : Int) * (1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795 : Int) = (-138628207804663309131621984442829022134790459747508927269978645465609446018248461424264517369957540212949806501335390433354393498021416504 : Int) * 1 * 1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogH0)) = N3.frac (-138628207804663309131621984442829022134790459747508927269978645465609446018248461424264517369957540212949806501335390433354393498021416504) (1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6590859056289953065987577548690054694778141894473080642468908128844219192729884634568833928479340768119385048672032103769544161225741066341265980561 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13714727822547358588898233856743770800415838387090943216100226814165686187695027500008396228578612157574462572448782634991702451204864084314333080292864284895163 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (118152202869 : Int) * (7401195534062896051530789091163194559091384819094537369128360333772623480464904231752340942955101888313048380772175047552888445090961 : Int) * (13714727822547358588898233856743770800415838387090943216100226814165686187695027500008396228578612157574462572448782634991702451204864084314333080292864284895163 : Int) = (874467556213736094086124870698765898731882307455804644126955567857235561582242223224659178457685954666528272464805985088848597571313191230167109 : Int) * 2080871052683 * 6590859056289953065987577548690054694778141894473080642468908128844219192729884634568833928479340768119385048672032103769544161225741066341265980561 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G035082P02LogY) * q11EdgeS005G035082P02LogP6) = N3.frac (874467556213736094086124870698765898731882307455804644126955567857235561582242223224659178457685954666528272464805985088848597571313191230167109) (13714727822547358588898233856743770800415838387090943216100226814165686187695027500008396228578612157574462572448782634991702451204864084314333080292864284895163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2080871052683 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-118152202869 : Int) * (-118152202869 : Int) * (4330024337894056561498489 : Int) = (13959943042797331831161 : Int) * 2080871052683 * 2080871052683 := by decide +kernel
  have hBridge37 : (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) = N3.frac (13959943042797331831161) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G035082P02LogY ^ 2) = (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogY) := pow_two q11EdgeS005G035082P02LogY
  have hBridge39 : (q11EdgeS005G035082P02LogY ^ 2) = N3.frac (13959943042797331831161) (4330024337894056561498489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4330024337894056561498489 - (13959943042797331831161 : Int) * 1) * (4330024337894056561498489 : Int) = (4316064394851259229667328 : Int) * 1 * 4330024337894056561498489 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G035082P02LogY ^ 2)) = N3.frac (4316064394851259229667328) (4330024337894056561498489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13714727822547358588898233856743770800415838387090943216100226814165686187695027500008396228578612157574462572448782634991702451204864084314333080292864284895163 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4330024337894056561498489 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (13670511715590475843380197468815047327660533337689841963983070695665144413063246031346899493571768747238589423131248972413622771660736263520112386429770348363776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4316064394851259229667328 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (874467556213736094086124870698765898731882307455804644126955567857235561582242223224659178457685954666528272464805985088848597571313191230167109 : Int) * 4330024337894056561498489 * (13670511715590475843380197468815047327660533337689841963983070695665144413063246031346899493571768747238589423131248972413622771660736263520112386429770348363776 : Int) = (874467556213736094086124870698765898731882307455804644126955567857235561582242223224659178457685954666528272464805985088848597571313191230167109 : Int) * 13714727822547358588898233856743770800415838387090943216100226814165686187695027500008396228578612157574462572448782634991702451204864084314333080292864284895163 * (4316064394851259229667328 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G035082P02LogY) * q11EdgeS005G035082P02LogP6) / ((1 : Rat) - (q11EdgeS005G035082P02LogY ^ 2))) = N3.frac (874467556213736094086124870698765898731882307455804644126955567857235561582242223224659178457685954666528272464805985088848597571313191230167109) (13670511715590475843380197468815047327660533337689841963983070695665144413063246031346899493571768747238589423131248972413622771660736263520112386429770348363776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (13670511715590475843380197468815047327660533337689841963983070695665144413063246031346899493571768747238589423131248972413622771660736263520112386429770348363776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6835255857795237921690098734407523663830266668844920981991535347832572206531623015673449746785884373619294711565624486206811385830368131760056193214885174181888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (874467556213736094086124870698765898731882307455804644126955567857235561582242223224659178457685954666528272464805985088848597571313191230167109 : Int) * (6835255857795237921690098734407523663830266668844920981991535347832572206531623015673449746785884373619294711565624486206811385830368131760056193214885174181888 : Int) = (874467556213736094086124870698765898731882307455804644126955567857235561582242223224659178457685954666528272464805985088848597571313191230167109 : Int) * 1 * 13670511715590475843380197468815047327660533337689841963983070695665144413063246031346899493571768747238589423131248972413622771660736263520112386429770348363776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G035082P02LogY) * q11EdgeS005G035082P02LogP6) / ((1 : Rat) - (q11EdgeS005G035082P02LogY ^ 2)))) = N3.frac (874467556213736094086124870698765898731882307455804644126955567857235561582242223224659178457685954666528272464805985088848597571313191230167109) (6835255857795237921690098734407523663830266668844920981991535347832572206531623015673449746785884373619294711565624486206811385830368131760056193214885174181888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G035082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G035082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G035082P02LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G035082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((245339856227 : Int) * 1099511627776 - (981359424907 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G035082P02LogUp - q11EdgeS005G035082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (981359424907 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (981359424907 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (981359424907 : Int) = (1 : Int) * 1099511627776 * (981359424907 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P02LogUp - q11EdgeS005G035082P02LogDown) / q11EdgeS005G035082P02LogDown) = N3.frac (1) (981359424907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6835255857795237921690098734407523663830266668844920981991535347832572206531623015673449746785884373619294711565624486206811385830368131760056193214885174181888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-138628207804663309131621984442829022134790459747508927269978645465609446018248461424264517369957540212949806501335390433354393498021416504 : Int) * 6835255857795237921690098734407523663830266668844920981991535347832572206531623015673449746785884373619294711565624486206811385830368131760056193214885174181888 - (874467556213736094086124870698765898731882307455804644126955567857235561582242223224659178457685954666528272464805985088848597571313191230167109 : Int) * 1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795) * (2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880 : Int) = (-299164135913874715213593473445976132067198536806202700630426314912443596613976930611909277489750755903121002629829829410756123032259121977888166615043899238727621 : Int) * 1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795 * 6835255857795237921690098734407523663830266668844920981991535347832572206531623015673449746785884373619294711565624486206811385830368131760056193214885174181888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P02LogY) * q11EdgeS005G035082P02LogP6) / ((1 : Rat) - (q11EdgeS005G035082P02LogY ^ 2))))) = N3.frac (-299164135913874715213593473445976132067198536806202700630426314912443596613976930611909277489750755903121002629829829410756123032259121977888166615043899238727621) (2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G035082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (250966406369320545182293702387513791139092699766663987929033385173372297240703092673709693194634006866782041926647703856432188372105763504755176008961753088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-299164135913874715213593473445976132067198536806202700630426314912443596613976930611909277489750755903121002629829829410756123032259121977888166615043899238727621 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880) * (250966406369320545182293702387513791139092699766663987929033385173372297240703092673709693194634006866782041926647703856432188372105763504755176008961753088000000000000000000000 : Int) = (-202487172271249129892765199670806127866394211148686848753052617360700828541330512103567511800093695374246108811771037061950483314095178109509423579368072385861437887109410185909 : Int) * 2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P02LogY) * q11EdgeS005G035082P02LogP6) / ((1 : Rat) - (q11EdgeS005G035082P02LogY ^ 2))))) + ((q11EdgeS005G035082P02LogK : Rat) * L2.hi)) = N3.frac (-202487172271249129892765199670806127866394211148686848753052617360700828541330512103567511800093695374246108811771037061950483314095178109509423579368072385861437887109410185909) (250966406369320545182293702387513791139092699766663987929033385173372297240703092673709693194634006866782041926647703856432188372105763504755176008961753088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6835255857795237921690098734407523663830266668844920981991535347832572206531623015673449746785884373619294711565624486206811385830368131760056193214885174181888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-138628207804663309131621984442829022134790459747508927269978645465609446018248461424264517369957540212949806501335390433354393498021416504 : Int) * 6835255857795237921690098734407523663830266668844920981991535347832572206531623015673449746785884373619294711565624486206811385830368131760056193214885174181888 + (874467556213736094086124870698765898731882307455804644126955567857235561582242223224659178457685954666528272464805985088848597571313191230167109 : Int) * 1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795) * (2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880 : Int) = (-299164135913874041873575188869183685751048098756460677081049573942867618858189680540526859163238872915553590211644736183986325131650603564468036703886652010053691 : Int) * 1219431993827727042944552330633576335448416816296249462083530991905966848795025779705064807122890828922458770205763341024525021914793651795 * 6835255857795237921690098734407523663830266668844920981991535347832572206531623015673449746785884373619294711565624486206811385830368131760056193214885174181888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P02LogY) * q11EdgeS005G035082P02LogP6) / ((1 : Rat) - (q11EdgeS005G035082P02LogY ^ 2))))) = N3.frac (-299164135913874041873575188869183685751048098756460677081049573942867618858189680540526859163238872915553590211644736183986325131650603564468036703886652010053691) (2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (981359424907 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-299164135913874041873575188869183685751048098756460677081049573942867618858189680540526859163238872915553590211644736183986325131650603564468036703886652010053691 : Int) * 981359424907 + (1 : Int) * 2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880) * (2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880 : Int) = (-299164135911192482560583874177363326172715022624482193511913532323869163751405133559235435044808074133011067862486187018959953168557596151702483022966108421537851 : Int) * 2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880 * 981359424907 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P02LogY) * q11EdgeS005G035082P02LogP6) / ((1 : Rat) - (q11EdgeS005G035082P02LogY ^ 2))))) + ((q11EdgeS005G035082P02LogUp - q11EdgeS005G035082P02LogDown) / q11EdgeS005G035082P02LogDown)) = N3.frac (-299164135911192482560583874177363326172715022624482193511913532323869163751405133559235435044808074133011067862486187018959953168557596151702483022966108421537851) (2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G035082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (250966406369320545182293702387513791139092699766663987929033385173372297240703092673709693194634006866782041926647703856432188372105763504755176008961753088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-299164135911192482560583874177363326172715022624482193511913532323869163751405133559235435044808074133011067862486187018959953168557596151702483022966108421537851 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880) * (250966406369320545182293702387513791139092699766663987929033385173372297240703092673709693194634006866782041926647703856432188372105763504755176008961753088000000000000000000000 : Int) = (-202487172270993332253334088070515450557898288850783081765339048172003039593210534327842205981110869462615076543260580225665884169383274417895720235440452208791068964457382026571 : Int) * 2631573505251166599850688012746896610574652667505294578066741108915540299514674861034278152512565483843428463952765427189622383544691730727621634387730792060026880 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P02LogY) * q11EdgeS005G035082P02LogP6) / ((1 : Rat) - (q11EdgeS005G035082P02LogY ^ 2))))) + ((q11EdgeS005G035082P02LogUp - q11EdgeS005G035082P02LogDown) / q11EdgeS005G035082P02LogDown)) + ((q11EdgeS005G035082P02LogK : Rat) * L2.lo)) = N3.frac (-202487172270993332253334088070515450557898288850783081765339048172003039593210534327842205981110869462615076543260580225665884169383274417895720235440452208791068964457382026571) (250966406369320545182293702387513791139092699766663987929033385173372297240703092673709693194634006866782041926647703856432188372105763504755176008961753088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (250966406369320545182293702387513791139092699766663987929033385173372297240703092673709693194634006866782041926647703856432188372105763504755176008961753088000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-887118732777 : Int) * 250966406369320545182293702387513791139092699766663987929033385173372297240703092673709693194634006866782041926647703856432188372105763504755176008961753088000000000000000000000 ≤ (-202487172271249129892765199670806127866394211148686848753052617360700828541330512103567511800093695374246108811771037061950483314095178109509423579368072385861437887109410185909 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-202487172271249129892765199670806127866394211148686848753052617360700828541330512103567511800093695374246108811771037061950483314095178109509423579368072385861437887109410185909 : Int) * 1099511627776 < ((-887118732777 : Int)+1) * 250966406369320545182293702387513791139092699766663987929033385173372297240703092673709693194634006866782041926647703856432188372105763504755176008961753088000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P02LogY) * q11EdgeS005G035082P02LogP6) / ((1 : Rat) - (q11EdgeS005G035082P02LogY ^ 2))))) + ((q11EdgeS005G035082P02LogK : Rat) * L2.hi))) = N3.frac (-887118732777) 1099511627776 := root129_rdn_cert (-887118732777 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (250966406369320545182293702387513791139092699766663987929033385173372297240703092673709693194634006866782041926647703856432188372105763504755176008961753088000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-887118732774 : Int)-1) * 250966406369320545182293702387513791139092699766663987929033385173372297240703092673709693194634006866782041926647703856432188372105763504755176008961753088000000000000000000000 < (-202487172270993332253334088070515450557898288850783081765339048172003039593210534327842205981110869462615076543260580225665884169383274417895720235440452208791068964457382026571 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-202487172270993332253334088070515450557898288850783081765339048172003039593210534327842205981110869462615076543260580225665884169383274417895720235440452208791068964457382026571 : Int) * 1099511627776 ≤ (-887118732774 : Int) * 250966406369320545182293702387513791139092699766663987929033385173372297240703092673709693194634006866782041926647703856432188372105763504755176008961753088000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P02LogY) * q11EdgeS005G035082P02LogP6) / ((1 : Rat) - (q11EdgeS005G035082P02LogY ^ 2))))) + ((q11EdgeS005G035082P02LogUp - q11EdgeS005G035082P02LogDown) / q11EdgeS005G035082P02LogDown)) + ((q11EdgeS005G035082P02LogK : Rat) * L2.lo))) = N3.frac (-887118732774) 1099511627776 := root129_rup_cert (-887118732774 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G035082P02LogPositive.lo = N3.frac (-887118732777) (1099511627776) := by simp only [q11EdgeS005G035082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G035082P02LogPositive.hi = N3.frac (-443559366387) (549755813888) := by simp only [q11EdgeS005G035082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-887118732777 : Int) * 1099511627776 = (-887118732777 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P02LogY) * q11EdgeS005G035082P02LogP6) / ((1 : Rat) - (q11EdgeS005G035082P02LogY ^ 2))))) + ((q11EdgeS005G035082P02LogK : Rat) * L2.hi))) = q11EdgeS005G035082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-887118732774 : Int) * 549755813888 = (-443559366387 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G035082P02LogY * q11EdgeS005G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P02LogY) * q11EdgeS005G035082P02LogP6) / ((1 : Rat) - (q11EdgeS005G035082P02LogY ^ 2))))) + ((q11EdgeS005G035082P02LogUp - q11EdgeS005G035082P02LogDown) / q11EdgeS005G035082P02LogDown)) + ((q11EdgeS005G035082P02LogK : Rat) * L2.lo))) = q11EdgeS005G035082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G035082P02LogValue : QI := ⟨((-887118732777 : Rat) / 1099511627776), ((-443559366387 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082P02LogValue_exact : logI q11EdgeS005G035082P02LogArgument = q11EdgeS005G035082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082P02LogArgument q11EdgeS005G035082P02LogK q11EdgeS005G035082P02LogPositive q11EdgeS005G035082P02LogValue q11EdgeS005G035082P02LogK_exact q11EdgeS005G035082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P02LogArgument = N3.frac (29527175355486990258228682005435373696361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 66164285611861082016257581382184025000000 < (29527175355486990258228682005435373696361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P02LogPositive.lo = N3.frac (-887118732777) (1099511627776) := by simp only [q11EdgeS005G035082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082P02LogPositive.hi = N3.frac (-443559366387) (549755813888) := by simp only [q11EdgeS005G035082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082P02LogValue.lo = N3.frac (-887118732777) (1099511627776) := by simp only [q11EdgeS005G035082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082P02LogValue.hi = N3.frac (-443559366387) (549755813888) := by simp only [q11EdgeS005G035082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-887118732777 : Int) * 1099511627776 = (-887118732777 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P02LogPositive.lo = q11EdgeS005G035082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-443559366387 : Int) * 549755813888 = (-443559366387 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082P02LogPositive.hi = q11EdgeS005G035082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082P02AtanMagnitude : Rat := ((159257795474844851731 : Rat) / 64530070013750000000)
def q11EdgeS005G035082P02AtanReduced : Rat := ((64530070013750000000 : Rat) / 159257795474844851731)
def q11EdgeS005G035082P02AtanRatio : Rat := ((-30197655447344851731 : Rat) / 383045660963439703462)
def q11EdgeS005G035082P02AtanDown : Rat := ((-10835089873 : Rat) / 137438953472)
def q11EdgeS005G035082P02AtanUp : Rat := ((-86680718983 : Rat) / 1099511627776)
def q11EdgeS005G035082P02AtanIndex : Nat := 2
theorem q11EdgeS005G035082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082P02AtanArgument = q11EdgeS005G035082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082P02AtanArgument = N3.frac (-159257795474844851731) (64530070013750000000) := by simp only [q11EdgeS005G035082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-159257795474844851731 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G035082P02AtanArgument) = N3.frac (159257795474844851731) (64530070013750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-159257795474844851731) (64530070013750000000))
  have hBridge8 : q11EdgeS005G035082P02AtanMagnitude = N3.frac (159257795474844851731) (64530070013750000000) := by simp only [q11EdgeS005G035082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (159257795474844851731 : Int) * 64530070013750000000 = (159257795474844851731 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G035082P02AtanArgument) = q11EdgeS005G035082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G035082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082P02AtanMagnitude = q11EdgeS005G035082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G035082P02AtanMagnitude = N3.frac (159257795474844851731) (64530070013750000000) := by simp only [q11EdgeS005G035082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 64530070013750000000 < (159257795474844851731 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (159257795474844851731 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (159257795474844851731 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 64530070013750000000 * (159257795474844851731 : Int) = (64530070013750000000 : Int) * 1 * (159257795474844851731 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082P02AtanMagnitude) = N3.frac (64530070013750000000) (159257795474844851731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082P02AtanReduced = N3.frac (64530070013750000000) (159257795474844851731) := by simp only [q11EdgeS005G035082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (159257795474844851731 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (159257795474844851731 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (64530070013750000000 : Int) * 159257795474844851731 = (64530070013750000000 : Int) * 159257795474844851731 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082P02AtanMagnitude) = q11EdgeS005G035082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082P02AtanIndex_exact : atIdx q11EdgeS005G035082P02AtanReduced = q11EdgeS005G035082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G035082P02AtanReduced = N3.frac (64530070013750000000) (159257795474844851731) := by simp only [q11EdgeS005G035082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (159257795474844851731 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 159257795474844851731 ≤ (64530070013750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (159257795474844851731 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 159257795474844851731 ≤ (64530070013750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (159257795474844851731 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (64530070013750000000 : Int) * 8 < (5 : Int) * 159257795474844851731 := by decide +kernel
  have hBridge37 : q11EdgeS005G035082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G035082P02AtanIndex]
theorem q11EdgeS005G035082P02AtanRatio_exact : (q11EdgeS005G035082P02AtanReduced - (q11EdgeS005G035082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082P02AtanReduced * ((q11EdgeS005G035082P02AtanIndex : Rat) / 4)) = q11EdgeS005G035082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G035082P02AtanReduced = N3.frac (64530070013750000000) (159257795474844851731) := by simp only [q11EdgeS005G035082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G035082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G035082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G035082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (159257795474844851731 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (318515590949689703462 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((64530070013750000000 : Int) * 2 - (1 : Int) * 159257795474844851731) * (318515590949689703462 : Int) = (-30197655447344851731 : Int) * 159257795474844851731 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P02AtanReduced - ((q11EdgeS005G035082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-30197655447344851731) (318515590949689703462) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (159257795474844851731 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (159257795474844851731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64530070013750000000 : Int) * (1 : Int) * (159257795474844851731 : Int) = (32265035006875000000 : Int) * 159257795474844851731 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P02AtanReduced * ((q11EdgeS005G035082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (32265035006875000000) (159257795474844851731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (159257795474844851731 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (159257795474844851731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 159257795474844851731 + (32265035006875000000 : Int) * 1) * (159257795474844851731 : Int) = (191522830481719851731 : Int) * 1 * 159257795474844851731 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082P02AtanReduced * ((q11EdgeS005G035082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (191522830481719851731) (159257795474844851731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (318515590949689703462 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (159257795474844851731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (383045660963439703462 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (191522830481719851731 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-30197655447344851731 : Int) * 159257795474844851731 * (383045660963439703462 : Int) = (-30197655447344851731 : Int) * 318515590949689703462 * (191522830481719851731 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082P02AtanReduced - ((q11EdgeS005G035082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P02AtanReduced * ((q11EdgeS005G035082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-30197655447344851731) (383045660963439703462) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082P02AtanRatio = N3.frac (-30197655447344851731) (383045660963439703462) := by simp only [q11EdgeS005G035082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (383045660963439703462 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (383045660963439703462 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-30197655447344851731 : Int) * 383045660963439703462 = (-30197655447344851731 : Int) * 383045660963439703462 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082P02AtanReduced - ((q11EdgeS005G035082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P02AtanReduced * ((q11EdgeS005G035082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082P02AtanDown_exact : rdn q11EdgeS005G035082P02AtanRatio = q11EdgeS005G035082P02AtanDown := by
  have hBridge1 : q11EdgeS005G035082P02AtanRatio = N3.frac (-30197655447344851731) (383045660963439703462) := by simp only [q11EdgeS005G035082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (383045660963439703462 : Nat) := by decide +kernel
  have hInt3 : (-86680718984 : Int) * 383045660963439703462 ≤ (-30197655447344851731 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-30197655447344851731 : Int) * 1099511627776 < ((-86680718984 : Int)+1) * 383045660963439703462 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082P02AtanRatio) = N3.frac (-86680718984) 1099511627776 := root129_rdn_cert (-86680718984 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-86680718984 : Int) * 137438953472 = (-10835089873 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082P02AtanRatio) = q11EdgeS005G035082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082P02AtanUp_exact : rup q11EdgeS005G035082P02AtanRatio = q11EdgeS005G035082P02AtanUp := by
  have hBridge1 : q11EdgeS005G035082P02AtanRatio = N3.frac (-30197655447344851731) (383045660963439703462) := by simp only [q11EdgeS005G035082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (383045660963439703462 : Nat) := by decide +kernel
  have hInt3 : ((-86680718983 : Int)-1) * 383045660963439703462 < (-30197655447344851731 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-30197655447344851731 : Int) * 1099511627776 ≤ (-86680718983 : Int) * 383045660963439703462 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082P02AtanRatio) = N3.frac (-86680718983) 1099511627776 := root129_rup_cert (-86680718983 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P02AtanUp = N3.frac (-86680718983) (1099511627776) := by simp only [q11EdgeS005G035082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-86680718983 : Int) * 1099511627776 = (-86680718983 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082P02AtanRatio) = q11EdgeS005G035082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082P02AtanH0 : Rat := ((8315805565559583885711608150530408848582479589761566029853795255262322667922165049322761705327079604117143208086117 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G035082P02AtanH1 : Rat := ((146502607818789828177665234596310220421555104018456286728325371005317464867969890014540180667 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G035082P02AtanH2 : Rat := ((4650175218190197114636113206567518167387050206729043414459475874140197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G035082P02AtanH3 : Rat := ((35154492905493400092353714153963895705363673855 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G035082P02AtanH4 : Rat := ((206727532693260504997463 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G035082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P02AtanP1 : Rat := ((117399172555987156129 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G035082P02AtanP2 : Rat := ((13782565716830447853480368156413022264641 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G035082P02AtanP3 : Rat := ((1618061810854410559449385553552037670102425179711708823134689 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G035082P02AtanP4 : Rat := ((189959117738749996885298270500622643418687729903432278355021669735081180238858881 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G035082P02AtanP5 : Rat := ((22301043241994591601678083881369717047368545455361218639069250307707610295001649080198554183345231649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G035082P02AtanP6 : Rat := ((2618124023745454293341588188435136008584015201691618399831248104357518836806281757818441472186689172796426028340235126721 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G035082P02AtanH6_exact : hsum (-q11EdgeS005G035082P02AtanDown ^ 2) 6 0 = q11EdgeS005G035082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge8 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (-117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082P02AtanH5_exact : hsum (-q11EdgeS005G035082P02AtanDown ^ 2) 5 1 = q11EdgeS005G035082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge8 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (-117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-117399172555987156129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH6)) = q11EdgeS005G035082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P02AtanDown ^ 2) 5 0 q11EdgeS005G035082P02AtanH6 q11EdgeS005G035082P02AtanH5 q11EdgeS005G035082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_33177f18482d9581 : q11EdgeS005G035082P02AtanH4 = N3.frac (206727532693260504997463) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanH4_exact : hsum (-q11EdgeS005G035082P02AtanDown ^ 2) 4 2 = q11EdgeS005G035082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge8 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (-117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P02AtanH4 = N3.frac (206727532693260504997463) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_33177f18482d9581
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-117399172555987156129 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-117399172555987156129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH5) = N3.frac (-117399172555987156129) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-117399172555987156129 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206727532693260504997463 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH5)) = N3.frac (206727532693260504997463) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206727532693260504997463 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206727532693260504997463 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH5)) = q11EdgeS005G035082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P02AtanDown ^ 2) 4 1 q11EdgeS005G035082P02AtanH5 q11EdgeS005G035082P02AtanH4 q11EdgeS005G035082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8262d9093ad083fe : q11EdgeS005G035082P02AtanH3 = N3.frac (35154492905493400092353714153963895705363673855) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanH3_exact : hsum (-q11EdgeS005G035082P02AtanDown ^ 2) 3 3 = q11EdgeS005G035082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge8 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (-117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P02AtanH3 = N3.frac (35154492905493400092353714153963895705363673855) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8262d9093ad083fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P02AtanH4 = N3.frac (206727532693260504997463) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_33177f18482d9581
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-117399172555987156129 : Int) * (206727532693260504997463 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-24269641282729566262694798558729845729900727 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH4) = N3.frac (-24269641282729566262694798558729845729900727) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-24269641282729566262694798558729845729900727 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35154492905493400092353714153963895705363673855 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH4)) = N3.frac (35154492905493400092353714153963895705363673855) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35154492905493400092353714153963895705363673855 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35154492905493400092353714153963895705363673855 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH4)) = q11EdgeS005G035082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P02AtanDown ^ 2) 3 2 q11EdgeS005G035082P02AtanH4 q11EdgeS005G035082P02AtanH3 q11EdgeS005G035082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_acbdd8106602bc69 : q11EdgeS005G035082P02AtanH2 = N3.frac (4650175218190197114636113206567518167387050206729043414459475874140197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanH2_exact : hsum (-q11EdgeS005G035082P02AtanDown ^ 2) 2 4 = q11EdgeS005G035082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge8 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (-117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P02AtanH2 = N3.frac (4650175218190197114636113206567518167387050206729043414459475874140197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_acbdd8106602bc69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P02AtanH3 = N3.frac (35154492905493400092353714153963895705363673855) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8262d9093ad083fe
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-117399172555987156129 : Int) * (35154492905493400092353714153963895705363673855 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-4127108378730245957989431451726569364117012895222153578344920307295 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH3) = N3.frac (-4127108378730245957989431451726569364117012895222153578344920307295) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-4127108378730245957989431451726569364117012895222153578344920307295 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4650175218190197114636113206567518167387050206729043414459475874140197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH3)) = N3.frac (4650175218190197114636113206567518167387050206729043414459475874140197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4650175218190197114636113206567518167387050206729043414459475874140197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4650175218190197114636113206567518167387050206729043414459475874140197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH3)) = q11EdgeS005G035082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P02AtanDown ^ 2) 2 3 q11EdgeS005G035082P02AtanH3 q11EdgeS005G035082P02AtanH2 q11EdgeS005G035082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_350ba5c9c4a87334 : q11EdgeS005G035082P02AtanH1 = N3.frac (146502607818789828177665234596310220421555104018456286728325371005317464867969890014540180667) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanH1_exact : hsum (-q11EdgeS005G035082P02AtanDown ^ 2) 1 5 = q11EdgeS005G035082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge8 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (-117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P02AtanH1 = N3.frac (146502607818789828177665234596310220421555104018456286728325371005317464867969890014540180667) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_350ba5c9c4a87334
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P02AtanH2 = N3.frac (4650175218190197114636113206567518167387050206729043414459475874140197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_acbdd8106602bc69
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-117399172555987156129 : Int) * (4650175218190197114636113206567518167387050206729043414459475874140197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-545926722855886174838188535741765579347770649303486364471017682451935208695978463073817413 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH2) = N3.frac (-545926722855886174838188535741765579347770649303486364471017682451935208695978463073817413) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-545926722855886174838188535741765579347770649303486364471017682451935208695978463073817413 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146502607818789828177665234596310220421555104018456286728325371005317464867969890014540180667 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH2)) = N3.frac (146502607818789828177665234596310220421555104018456286728325371005317464867969890014540180667) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146502607818789828177665234596310220421555104018456286728325371005317464867969890014540180667 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146502607818789828177665234596310220421555104018456286728325371005317464867969890014540180667 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH2)) = q11EdgeS005G035082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P02AtanDown ^ 2) 1 4 q11EdgeS005G035082P02AtanH2 q11EdgeS005G035082P02AtanH1 q11EdgeS005G035082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2405115468987db7 : q11EdgeS005G035082P02AtanH0 = N3.frac (8315805565559583885711608150530408848582479589761566029853795255262322667922165049322761705327079604117143208086117) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanH0_exact : hsum (-q11EdgeS005G035082P02AtanDown ^ 2) 0 6 = q11EdgeS005G035082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge8 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (-117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P02AtanH0 = N3.frac (8315805565559583885711608150530408848582479589761566029853795255262322667922165049322761705327079604117143208086117) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2405115468987db7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P02AtanH1 = N3.frac (146502607818789828177665234596310220421555104018456286728325371005317464867969890014540180667) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_350ba5c9c4a87334
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-117399172555987156129 : Int) * (146502607818789828177665234596310220421555104018456286728325371005317464867969890014540180667 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-17199284935220220156731323773645218470822202972978202594986278289400106628484045437396532781821317232647196358043 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH1) = N3.frac (-17199284935220220156731323773645218470822202972978202594986278289400106628484045437396532781821317232647196358043) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-17199284935220220156731323773645218470822202972978202594986278289400106628484045437396532781821317232647196358043 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8315805565559583885711608150530408848582479589761566029853795255262322667922165049322761705327079604117143208086117 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH1)) = N3.frac (8315805565559583885711608150530408848582479589761566029853795255262322667922165049322761705327079604117143208086117) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8315805565559583885711608150530408848582479589761566029853795255262322667922165049322761705327079604117143208086117 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8315805565559583885711608150530408848582479589761566029853795255262322667922165049322761705327079604117143208086117 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P02AtanDown ^ 2)) * q11EdgeS005G035082P02AtanH1)) = q11EdgeS005G035082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P02AtanDown ^ 2) 0 5 q11EdgeS005G035082P02AtanH1 q11EdgeS005G035082P02AtanH0 q11EdgeS005G035082P02AtanH1_exact hBridge33
theorem q11EdgeS005G035082P02AtanP0_exact : (q11EdgeS005G035082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G035082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58bcc9a3ea321d4c : q11EdgeS005G035082P02AtanP1 = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanP1_exact : (q11EdgeS005G035082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G035082P02AtanP1 = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_58bcc9a3ea321d4c
  have hBridge2 : q11EdgeS005G035082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge10 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (117399172555987156129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P02AtanP0 * (q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117399172555987156129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (117399172555987156129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P02AtanP0 * (q11EdgeS005G035082P02AtanDown ^ 2)) = q11EdgeS005G035082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P02AtanDown ^ 2) 0 q11EdgeS005G035082P02AtanP0 q11EdgeS005G035082P02AtanP1 q11EdgeS005G035082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15a0d02edf00326c : q11EdgeS005G035082P02AtanP2 = N3.frac (13782565716830447853480368156413022264641) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanP2_exact : (q11EdgeS005G035082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G035082P02AtanP2 = N3.frac (13782565716830447853480368156413022264641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_15a0d02edf00326c
  have hBridge2 : q11EdgeS005G035082P02AtanP1 = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_58bcc9a3ea321d4c
  have hBridge3 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge10 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117399172555987156129 : Int) * (117399172555987156129 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (13782565716830447853480368156413022264641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P02AtanP1 * (q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (13782565716830447853480368156413022264641) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13782565716830447853480368156413022264641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (13782565716830447853480368156413022264641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P02AtanP1 * (q11EdgeS005G035082P02AtanDown ^ 2)) = q11EdgeS005G035082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P02AtanDown ^ 2) 1 q11EdgeS005G035082P02AtanP1 q11EdgeS005G035082P02AtanP2 q11EdgeS005G035082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_df0f0b4a584cca67 : q11EdgeS005G035082P02AtanP3 = N3.frac (1618061810854410559449385553552037670102425179711708823134689) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanP3_exact : (q11EdgeS005G035082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G035082P02AtanP3 = N3.frac (1618061810854410559449385553552037670102425179711708823134689) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_df0f0b4a584cca67
  have hBridge2 : q11EdgeS005G035082P02AtanP2 = N3.frac (13782565716830447853480368156413022264641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_15a0d02edf00326c
  have hBridge3 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge10 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13782565716830447853480368156413022264641 : Int) * (117399172555987156129 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1618061810854410559449385553552037670102425179711708823134689 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P02AtanP2 * (q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (1618061810854410559449385553552037670102425179711708823134689) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1618061810854410559449385553552037670102425179711708823134689 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1618061810854410559449385553552037670102425179711708823134689 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P02AtanP2 * (q11EdgeS005G035082P02AtanDown ^ 2)) = q11EdgeS005G035082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P02AtanDown ^ 2) 2 q11EdgeS005G035082P02AtanP2 q11EdgeS005G035082P02AtanP3 q11EdgeS005G035082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bc202bc2b180b038 : q11EdgeS005G035082P02AtanP4 = N3.frac (189959117738749996885298270500622643418687729903432278355021669735081180238858881) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanP4_exact : (q11EdgeS005G035082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G035082P02AtanP4 = N3.frac (189959117738749996885298270500622643418687729903432278355021669735081180238858881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bc202bc2b180b038
  have hBridge2 : q11EdgeS005G035082P02AtanP3 = N3.frac (1618061810854410559449385553552037670102425179711708823134689) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_df0f0b4a584cca67
  have hBridge3 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge10 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1618061810854410559449385553552037670102425179711708823134689 : Int) * (117399172555987156129 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (189959117738749996885298270500622643418687729903432278355021669735081180238858881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P02AtanP3 * (q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (189959117738749996885298270500622643418687729903432278355021669735081180238858881) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189959117738749996885298270500622643418687729903432278355021669735081180238858881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (189959117738749996885298270500622643418687729903432278355021669735081180238858881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P02AtanP3 * (q11EdgeS005G035082P02AtanDown ^ 2)) = q11EdgeS005G035082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P02AtanDown ^ 2) 3 q11EdgeS005G035082P02AtanP3 q11EdgeS005G035082P02AtanP4 q11EdgeS005G035082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5a4e6d8e9798decb : q11EdgeS005G035082P02AtanP5 = N3.frac (22301043241994591601678083881369717047368545455361218639069250307707610295001649080198554183345231649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanP5_exact : (q11EdgeS005G035082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G035082P02AtanP5 = N3.frac (22301043241994591601678083881369717047368545455361218639069250307707610295001649080198554183345231649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5a4e6d8e9798decb
  have hBridge2 : q11EdgeS005G035082P02AtanP4 = N3.frac (189959117738749996885298270500622643418687729903432278355021669735081180238858881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bc202bc2b180b038
  have hBridge3 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge10 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189959117738749996885298270500622643418687729903432278355021669735081180238858881 : Int) * (117399172555987156129 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (22301043241994591601678083881369717047368545455361218639069250307707610295001649080198554183345231649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P02AtanP4 * (q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (22301043241994591601678083881369717047368545455361218639069250307707610295001649080198554183345231649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22301043241994591601678083881369717047368545455361218639069250307707610295001649080198554183345231649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (22301043241994591601678083881369717047368545455361218639069250307707610295001649080198554183345231649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P02AtanP4 * (q11EdgeS005G035082P02AtanDown ^ 2)) = q11EdgeS005G035082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P02AtanDown ^ 2) 4 q11EdgeS005G035082P02AtanP4 q11EdgeS005G035082P02AtanP5 q11EdgeS005G035082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f13dd9cf710fbfda : q11EdgeS005G035082P02AtanP6 = N3.frac (2618124023745454293341588188435136008584015201691618399831248104357518836806281757818441472186689172796426028340235126721) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanP6_exact : (q11EdgeS005G035082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G035082P02AtanP6 = N3.frac (2618124023745454293341588188435136008584015201691618399831248104357518836806281757818441472186689172796426028340235126721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f13dd9cf710fbfda
  have hBridge2 : q11EdgeS005G035082P02AtanP5 = N3.frac (22301043241994591601678083881369717047368545455361218639069250307707610295001649080198554183345231649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5a4e6d8e9798decb
  have hBridge3 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10835089873 : Int) * (-10835089873 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (117399172555987156129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P02AtanDown ^ 2) = (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanDown) := pow_two q11EdgeS005G035082P02AtanDown
  have hBridge10 : (q11EdgeS005G035082P02AtanDown ^ 2) = N3.frac (117399172555987156129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22301043241994591601678083881369717047368545455361218639069250307707610295001649080198554183345231649 : Int) * (117399172555987156129 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (2618124023745454293341588188435136008584015201691618399831248104357518836806281757818441472186689172796426028340235126721 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P02AtanP5 * (q11EdgeS005G035082P02AtanDown ^ 2)) = N3.frac (2618124023745454293341588188435136008584015201691618399831248104357518836806281757818441472186689172796426028340235126721) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2618124023745454293341588188435136008584015201691618399831248104357518836806281757818441472186689172796426028340235126721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (2618124023745454293341588188435136008584015201691618399831248104357518836806281757818441472186689172796426028340235126721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P02AtanP5 * (q11EdgeS005G035082P02AtanDown ^ 2)) = q11EdgeS005G035082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P02AtanDown ^ 2) 5 q11EdgeS005G035082P02AtanP5 q11EdgeS005G035082P02AtanP6 q11EdgeS005G035082P02AtanP5_exact hBridge19
def q11EdgeS005G035082P02AtanSeries : QI := ⟨((-22125845517522311570623669312566646552808908580996486613878351579996672972157993842885052084490129251636049289919281746972287745042300051174222315417 : Rat) / (45045 * 2 ^ 481)), ((-22125845517266330214843449960093870216139445328085539845882871707707932427903176690683284061285206968318213451773649269848023267063505617629718134887 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G035082P02AtanShifted : QI := ⟨((10325396757899048697743850947657677373557975752466365137093008879615692433723064285964200230877769854706619907294996633158771817051721256537544087696946883950964151 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2065079351584692196443863300176271651713445876570219536216826627130135934621270697972991752168351726526698321801914336489047555056987355025334804185258576192491637 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS005G035082P02AtanPositive : QI := ⟨((6360979052293903123384798668997354644730474419992763942831219629617418192369128702777403808767037986554351536935274394834876162465035750752837725051291366148255627 : Rat) / (859165191650390625 * 2 ^ 481)), ((31804895261493927901533563782786282536989743145982739170915057642899566552564888075574265982817825277431340404392975484765410678288843721251944365355761267400086089 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G035082P02AtanValue : QI := ⟨((-651912349629 : Rat) / 549755813888), ((-162978087407 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f9a60785ce378dd0 : q11EdgeS005G035082P02AtanSeries.lo = N3.frac (-22125845517522311570623669312566646552808908580996486613878351579996672972157993842885052084490129251636049289919281746972287745042300051174222315417) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_403ee9b736b29e0c : q11EdgeS005G035082P02AtanSeries.hi = N3.frac (-22125845517266330214843449960093870216139445328085539845882871707707932427903176690683284061285206968318213451773649269848023267063505617629718134887) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanSeries_exact : atser q11EdgeS005G035082P02AtanRatio = q11EdgeS005G035082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082P02AtanRatio q11EdgeS005G035082P02AtanDown q11EdgeS005G035082P02AtanUp q11EdgeS005G035082P02AtanH0 q11EdgeS005G035082P02AtanP6 q11EdgeS005G035082P02AtanSeries
    q11EdgeS005G035082P02AtanDown_exact q11EdgeS005G035082P02AtanUp_exact q11EdgeS005G035082P02AtanH0_exact q11EdgeS005G035082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P02AtanDown = N3.frac (-10835089873) (137438953472) := by simp only [q11EdgeS005G035082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P02AtanUp = N3.frac (-86680718983) (1099511627776) := by simp only [q11EdgeS005G035082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P02AtanH0 = N3.frac (8315805565559583885711608150530408848582479589761566029853795255262322667922165049322761705327079604117143208086117) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2405115468987db7
  have hBridge7 : q11EdgeS005G035082P02AtanP6 = N3.frac (2618124023745454293341588188435136008584015201691618399831248104357518836806281757818441472186689172796426028340235126721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f13dd9cf710fbfda
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-10835089873 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-10835089873 : Int) * (8315805565559583885711608150530408848582479589761566029853795255262322667922165049322761705327079604117143208086117 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-90102500669231684938167834870356292493825615008254738574689672640908242297661792478151600861781650371234507479624618018593141 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanH0) = N3.frac (-90102500669231684938167834870356292493825615008254738574689672640908242297661792478151600861781650371234507479624618018593141) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G035082P02AtanDown) = N3.frac (10835089873) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-10835089873) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (10835089873 : Int) * (2618124023745454293341588188435136008584015201691618399831248104357518836806281757818441472186689172796426028340235126721 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (28367609095942383343569813510249957883986304181526906992992021244474599520086483136923233767933207021565302750262892619973578796433 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G035082P02AtanDown) * q11EdgeS005G035082P02AtanP6) = N3.frac (28367609095942383343569813510249957883986304181526906992992021244474599520086483136923233767933207021565302750262892619973578796433) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (28367609095942383343569813510249957883986304181526906992992021244474599520086483136923233767933207021565302750262892619973578796433 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (28367609095942383343569813510249957883986304181526906992992021244474599520086483136923233767933207021565302750262892619973578796433 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G035082P02AtanDown) * q11EdgeS005G035082P02AtanP6) / (13 : Rat)) = N3.frac (28367609095942383343569813510249957883986304181526906992992021244474599520086483136923233767933207021565302750262892619973578796433) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-90102500669231684938167834870356292493825615008254738574689672640908242297661792478151600861781650371234507479624618018593141 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (28367609095942383343569813510249957883986304181526906992992021244474599520086483136923233767933207021565302750262892619973578796433 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-22125845517522311570623669312566646552808908580996486613878351579996672972157993842885052084490129251636049289919281746972287745042300051174222315417 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanH0) - (((-q11EdgeS005G035082P02AtanDown) * q11EdgeS005G035082P02AtanP6) / (13 : Rat))) = N3.frac (-22125845517522311570623669312566646552808908580996486613878351579996672972157993842885052084490129251636049289919281746972287745042300051174222315417) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-90102500669231684938167834870356292493825615008254738574689672640908242297661792478151600861781650371234507479624618018593141 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (28367609095942383343569813510249957883986304181526906992992021244474599520086483136923233767933207021565302750262892619973578796433 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-22125845517522114983092634431850075614001282548788350588790373598531211537450769633910377885161990373626037512794622299424228423196443634273163034727 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanH0) + (((-q11EdgeS005G035082P02AtanDown) * q11EdgeS005G035082P02AtanP6) / (13 : Rat))) = N3.frac (-22125845517522114983092634431850075614001282548788350588790373598531211537450769633910377885161990373626037512794622299424228423196443634273163034727) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-86680718983 : Int) * 137438953472 - (-10835089873 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G035082P02AtanUp - q11EdgeS005G035082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-22125845517522114983092634431850075614001282548788350588790373598531211537450769633910377885161990373626037512794622299424228423196443634273163034727 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-22125845517266330214843449960093870216139445328085539845882871707707932427903176690683284061285206968318213451773649269848023267063505617629718134887 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanH0) + (((-q11EdgeS005G035082P02AtanDown) * q11EdgeS005G035082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P02AtanUp - q11EdgeS005G035082P02AtanDown)) = N3.frac (-22125845517266330214843449960093870216139445328085539845882871707707932427903176690683284061285206968318213451773649269848023267063505617629718134887) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G035082P02AtanSeries.lo = N3.frac (-22125845517522311570623669312566646552808908580996486613878351579996672972157993842885052084490129251636049289919281746972287745042300051174222315417) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f9a60785ce378dd0
  have hBridge53 : q11EdgeS005G035082P02AtanSeries.hi = N3.frac (-22125845517266330214843449960093870216139445328085539845882871707707932427903176690683284061285206968318213451773649269848023267063505617629718134887) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_403ee9b736b29e0c
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-22125845517522311570623669312566646552808908580996486613878351579996672972157993842885052084490129251636049289919281746972287745042300051174222315417 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-22125845517522311570623669312566646552808908580996486613878351579996672972157993842885052084490129251636049289919281746972287745042300051174222315417 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanH0) - (((-q11EdgeS005G035082P02AtanDown) * q11EdgeS005G035082P02AtanP6) / (13 : Rat))) = q11EdgeS005G035082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-22125845517266330214843449960093870216139445328085539845882871707707932427903176690683284061285206968318213451773649269848023267063505617629718134887 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-22125845517266330214843449960093870216139445328085539845882871707707932427903176690683284061285206968318213451773649269848023267063505617629718134887 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G035082P02AtanDown * q11EdgeS005G035082P02AtanH0) + (((-q11EdgeS005G035082P02AtanDown) * q11EdgeS005G035082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P02AtanUp - q11EdgeS005G035082P02AtanDown)) = q11EdgeS005G035082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7bf99880567f2474 : q11EdgeS005G035082P02AtanShifted.lo = N3.frac (10325396757899048697743850947657677373557975752466365137093008879615692433723064285964200230877769854706619907294996633158771817051721256537544087696946883950964151) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9f4226139e8fc90 : q11EdgeS005G035082P02AtanShifted.hi = N3.frac (2065079351584692196443863300176271651713445876570219536216826627130135934621270697972991752168351726526698321801914336489047555056987355025334804185258576192491637) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanShifted_exact : atanS q11EdgeS005G035082P02AtanReduced = q11EdgeS005G035082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082P02AtanReduced q11EdgeS005G035082P02AtanRatio q11EdgeS005G035082P02AtanIndex q11EdgeS005G035082P02AtanSeries q11EdgeS005G035082P02AtanShifted
    q11EdgeS005G035082P02AtanIndex_exact q11EdgeS005G035082P02AtanRatio_exact q11EdgeS005G035082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P02AtanSeries.lo = N3.frac (-22125845517522311570623669312566646552808908580996486613878351579996672972157993842885052084490129251636049289919281746972287745042300051174222315417) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f9a60785ce378dd0
  have hBridge9 : q11EdgeS005G035082P02AtanSeries.hi = N3.frac (-22125845517266330214843449960093870216139445328085539845882871707707932427903176690683284061285206968318213451773649269848023267063505617629718134887) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_403ee9b736b29e0c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-22125845517522311570623669312566646552808908580996486613878351579996672972157993842885052084490129251636049289919281746972287745042300051174222315417 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (10325396757899048697743850947657677373557975752466365137093008879615692433723064285964200230877769854706619907294996633158771817051721256537544087696946883950964151 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G035082P02AtanSeries.lo) = N3.frac (10325396757899048697743850947657677373557975752466365137093008879615692433723064285964200230877769854706619907294996633158771817051721256537544087696946883950964151) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-22125845517266330214843449960093870216139445328085539845882871707707932427903176690683284061285206968318213451773649269848023267063505617629718134887 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2065079351584692196443863300176271651713445876570219536216826627130135934621270697972991752168351726526698321801914336489047555056987355025334804185258576192491637 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G035082P02AtanSeries.hi) = N3.frac (2065079351584692196443863300176271651713445876570219536216826627130135934621270697972991752168351726526698321801914336489047555056987355025334804185258576192491637) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G035082P02AtanShifted.lo = N3.frac (10325396757899048697743850947657677373557975752466365137093008879615692433723064285964200230877769854706619907294996633158771817051721256537544087696946883950964151) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7bf99880567f2474
  have hBridge21 : q11EdgeS005G035082P02AtanShifted.hi = N3.frac (2065079351584692196443863300176271651713445876570219536216826627130135934621270697972991752168351726526698321801914336489047555056987355025334804185258576192491637) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c9f4226139e8fc90
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10325396757899048697743850947657677373557975752466365137093008879615692433723064285964200230877769854706619907294996633158771817051721256537544087696946883950964151 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (10325396757899048697743850947657677373557975752466365137093008879615692433723064285964200230877769854706619907294996633158771817051721256537544087696946883950964151 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G035082P02AtanSeries.lo) = q11EdgeS005G035082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2065079351584692196443863300176271651713445876570219536216826627130135934621270697972991752168351726526698321801914336489047555056987355025334804185258576192491637 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2065079351584692196443863300176271651713445876570219536216826627130135934621270697972991752168351726526698321801914336489047555056987355025334804185258576192491637 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G035082P02AtanSeries.hi) = q11EdgeS005G035082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G035082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bcd06c98fc280044 : q11EdgeS005G035082P02AtanPositive.lo = N3.frac (6360979052293903123384798668997354644730474419992763942831219629617418192369128702777403808767037986554351536935274394834876162465035750752837725051291366148255627) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_359da226809ca8df : q11EdgeS005G035082P02AtanPositive.hi = N3.frac (31804895261493927901533563782786282536989743145982739170915057642899566552564888075574265982817825277431340404392975484765410678288843721251944365355761267400086089) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P02AtanPositive_exact : atanP q11EdgeS005G035082P02AtanMagnitude = q11EdgeS005G035082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082P02AtanMagnitude q11EdgeS005G035082P02AtanReduced q11EdgeS005G035082P02AtanShifted q11EdgeS005G035082P02AtanPositive
    q11EdgeS005G035082P02AtanReduced_exact q11EdgeS005G035082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P02AtanMagnitude = N3.frac (159257795474844851731) (64530070013750000000) := by simp only [q11EdgeS005G035082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 64530070013750000000 < (159257795474844851731 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082P02AtanShifted.lo = N3.frac (10325396757899048697743850947657677373557975752466365137093008879615692433723064285964200230877769854706619907294996633158771817051721256537544087696946883950964151) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7bf99880567f2474
  have hBridge24 : q11EdgeS005G035082P02AtanShifted.hi = N3.frac (2065079351584692196443863300176271651713445876570219536216826627130135934621270697972991752168351726526698321801914336489047555056987355025334804185258576192491637) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c9f4226139e8fc90
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) - (2065079351584692196443863300176271651713445876570219536216826627130135934621270697972991752168351726526698321801914336489047555056987355025334804185258576192491637 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (6360979052293903123384798668997354644730474419992763942831219629617418192369128702777403808767037986554351536935274394834876162465035750752837725051291366148255627 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P02AtanShifted.hi) = N3.frac (6360979052293903123384798668997354644730474419992763942831219629617418192369128702777403808767037986554351536935274394834876162465035750752837725051291366148255627) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (10325396757899048697743850947657677373557975752466365137093008879615692433723064285964200230877769854706619907294996633158771817051721256537544087696946883950964151 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (31804895261493927901533563782786282536989743145982739170915057642899566552564888075574265982817825277431340404392975484765410678288843721251944365355761267400086089 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P02AtanShifted.lo) = N3.frac (31804895261493927901533563782786282536989743145982739170915057642899566552564888075574265982817825277431340404392975484765410678288843721251944365355761267400086089) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082P02AtanPositive.lo = N3.frac (6360979052293903123384798668997354644730474419992763942831219629617418192369128702777403808767037986554351536935274394834876162465035750752837725051291366148255627) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bcd06c98fc280044
  have hBridge46 : q11EdgeS005G035082P02AtanPositive.hi = N3.frac (31804895261493927901533563782786282536989743145982739170915057642899566552564888075574265982817825277431340404392975484765410678288843721251944365355761267400086089) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_359da226809ca8df
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (6360979052293903123384798668997354644730474419992763942831219629617418192369128702777403808767037986554351536935274394834876162465035750752837725051291366148255627 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (6360979052293903123384798668997354644730474419992763942831219629617418192369128702777403808767037986554351536935274394834876162465035750752837725051291366148255627 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P02AtanShifted.hi) = q11EdgeS005G035082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (31804895261493927901533563782786282536989743145982739170915057642899566552564888075574265982817825277431340404392975484765410678288843721251944365355761267400086089 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (31804895261493927901533563782786282536989743145982739170915057642899566552564888075574265982817825277431340404392975484765410678288843721251944365355761267400086089 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P02AtanShifted.lo) = q11EdgeS005G035082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082P02AtanValue_exact : atanI q11EdgeS005G035082P02AtanArgument = q11EdgeS005G035082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082P02AtanArgument q11EdgeS005G035082P02AtanMagnitude q11EdgeS005G035082P02AtanPositive q11EdgeS005G035082P02AtanValue
    q11EdgeS005G035082P02AtanMagnitude_exact q11EdgeS005G035082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P02AtanArgument = N3.frac (-159257795474844851731) (64530070013750000000) := by simp only [q11EdgeS005G035082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-159257795474844851731 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G035082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P02AtanPositive.lo = N3.frac (6360979052293903123384798668997354644730474419992763942831219629617418192369128702777403808767037986554351536935274394834876162465035750752837725051291366148255627) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bcd06c98fc280044
  have hBridge10 : q11EdgeS005G035082P02AtanPositive.hi = N3.frac (31804895261493927901533563782786282536989743145982739170915057642899566552564888075574265982817825277431340404392975484765410678288843721251944365355761267400086089) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_359da226809ca8df
  have hBridge11 : (-q11EdgeS005G035082P02AtanPositive.hi) = N3.frac (-31804895261493927901533563782786282536989743145982739170915057642899566552564888075574265982817825277431340404392975484765410678288843721251944365355761267400086089) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (31804895261493927901533563782786282536989743145982739170915057642899566552564888075574265982817825277431340404392975484765410678288843721251944365355761267400086089) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1303824699258 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-31804895261493927901533563782786282536989743145982739170915057642899566552564888075574265982817825277431340404392975484765410678288843721251944365355761267400086089 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11282851667746875401522175607016697495053111227995673243035544232486201056320846759145000819013583787224231450047009953731755369000512546109939541278540841076391936 rfl
  have hInt14 : (-31804895261493927901533563782786282536989743145982739170915057642899566552564888075574265982817825277431340404392975484765410678288843721251944365355761267400086089 : Int) * 1099511627776 < ((-1303824699258 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15538125247418810264101307519820685058513936527501997024155527324811480747408466587397202781392108473688550096042879825993406004991175383352844458721459158923608063 rfl
  have hBridge15 : (rdn (-q11EdgeS005G035082P02AtanPositive.hi)) = N3.frac (-1303824699258) 1099511627776 := root129_rdn_cert (-1303824699258 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G035082P02AtanPositive.lo) = N3.frac (-6360979052293903123384798668997354644730474419992763942831219629617418192369128702777403808767037986554351536935274394834876162465035750752837725051291366148255627) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6360979052293903123384798668997354644730474419992763942831219629617418192369128702777403808767037986554351536935274394834876162465035750752837725051291366148255627) (((859165191650390625 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1303824699256 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (-6360979052293903123384798668997354644730474419992763942831219629617418192369128702777403808767037986554351536935274394834876162465035750752837725051291366148255627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2260693108276194885793227424364836160447999973235840477832027459834453176474412062694706884699295255767069049579284784789392253635451152464194515476632214278504447 rfl
  have hInt19 : (-6360979052293903123384798668997354644730474419992763942831219629617418192369128702777403808767037986554351536935274394834876162465035750752837725051291366148255627 : Int) * 1099511627776 ≤ (-1303824699256 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3103502274756942247331469201002640350265409577863693575606186851625083184271450606613733835381843196415487259638693171155640021162886433428362284523367785721495552 rfl
  have hBridge20 : (rup (-q11EdgeS005G035082P02AtanPositive.lo)) = N3.frac (-1303824699256) 1099511627776 := root129_rup_cert (-1303824699256 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P02AtanValue.lo = N3.frac (-651912349629) (549755813888) := by simp only [q11EdgeS005G035082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G035082P02AtanValue.hi = N3.frac (-162978087407) (137438953472) := by simp only [q11EdgeS005G035082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1303824699258 : Int) * 549755813888 = (-651912349629 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G035082P02AtanPositive.hi)) = q11EdgeS005G035082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1303824699256 : Int) * 137438953472 = (-162978087407 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G035082P02AtanPositive.lo)) = q11EdgeS005G035082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G035082P02 : EV := ⟨⟨((628285324167 : Rat) / 1099511627776), ((314142662085 : Rat) / 549755813888)⟩, ⟨((-887118732777 : Rat) / 2199023255552), ((-443559366387 : Rat) / 1099511627776)⟩, ⟨((-651912349629 : Rat) / 549755813888), ((-162978087407 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G035082P02AtU_exact : edge q11EdgeS005G035082P02U q11EdgeS005G035082Y = q11EdgeS005G035082P02 := by
  refine q11Edge082_exact q11EdgeS005G035082P02U q11EdgeS005G035082Y q11EdgeS005G035082P02LogArgument q11EdgeS005G035082P02AtanArgument q11EdgeS005G035082P02LogValue q11EdgeS005G035082P02AtanValue q11EdgeS005G035082P02
    q11EdgeS005G035082P02LogArgument_exact q11EdgeS005G035082P02AtanArgument_exact q11EdgeS005G035082P02LogValue_exact q11EdgeS005G035082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P02U = N3.frac (-159257795474844851731) (257224193286442405000) := by simp only [q11EdgeS005G035082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-159257795474844851731 : Int) * 1 < (0 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G035082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082P02LogValue.lo = N3.frac (-887118732777) (1099511627776) := by simp only [q11EdgeS005G035082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082P02LogValue.hi = N3.frac (-443559366387) (549755813888) := by simp only [q11EdgeS005G035082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-887118732777 : Int) * (2199023255552 : Int) = (-887118732777 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.lo) = N3.frac (-887118732777) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-443559366387 : Int) * (1099511627776 : Int) = (-443559366387 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.hi) = N3.frac (-443559366387) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082P02AtanValue.lo = N3.frac (-651912349629) (549755813888) := by simp only [q11EdgeS005G035082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082P02AtanValue.hi = N3.frac (-162978087407) (137438953472) := by simp only [q11EdgeS005G035082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-443559366387 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1543070994163 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1543070994163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-159257795474844851731 : Int) * (-1543070994163 : Int) * (282820991463744739753622241280000 : Int) = (245746084791576568018736501446153 : Int) * 257224193286442405000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.hi) - (1 : Rat))) = N3.frac (245746084791576568018736501446153) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (-651912349629 : Int) * (1767631196648404623460139008 : Int) = (-525849369554845485467484375 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082P02AtanValue.lo) = N3.frac (-525849369554845485467484375) (1767631196648404623460139008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((245746084791576568018736501446153 : Int) * 1767631196648404623460139008 + (-525849369554845485467484375 : Int) * 282820991463744739753622241280000) * (282820991463744739753622241280000 : Int) = (161610185662801290343939001446153 : Int) * 282820991463744739753622241280000 * 1767631196648404623460139008 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P02AtanValue.lo)) = N3.frac (161610185662801290343939001446153) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-887118732777 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3086141988329 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.lo) - (1 : Rat)) = N3.frac (-3086141988329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-159257795474844851731 : Int) * (-3086141988329 : Int) * (565641982927489479507244482560000 : Int) = (491492169583630909423897537447499 : Int) * 257224193286442405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.lo) - (1 : Rat))) = N3.frac (491492169583630909423897537447499) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (441907799162101155865034752 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (-162978087407 : Int) * (441907799162101155865034752 : Int) = (-131462342388509714898078125 : Int) * 51444838657288481 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082P02AtanValue.hi) = N3.frac (-131462342388509714898078125) (441907799162101155865034752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (441907799162101155865034752 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((491492169583630909423897537447499 : Int) * 441907799162101155865034752 + (-131462342388509714898078125 : Int) * 565641982927489479507244482560000) * (565641982927489479507244482560000 : Int) = (323220371326338474354357537447499 : Int) * 565641982927489479507244482560000 * 441907799162101155865034752 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P02AtanValue.hi)) = N3.frac (323220371326338474354357537447499) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (282820991463744739753622241280000 : Nat) := by decide +kernel
  have hInt79 : (628285324167 : Int) * 282820991463744739753622241280000 ≤ (161610185662801290343939001446153 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (161610185662801290343939001446153 : Int) * 1099511627776 < ((628285324167 : Int)+1) * 282820991463744739753622241280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P02AtanValue.lo))) = N3.frac (628285324167) 1099511627776 := root129_rdn_cert (628285324167 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (565641982927489479507244482560000 : Nat) := by decide +kernel
  have hInt83 : ((628285324170 : Int)-1) * 565641982927489479507244482560000 < (323220371326338474354357537447499 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (323220371326338474354357537447499 : Int) * 1099511627776 ≤ (628285324170 : Int) * 565641982927489479507244482560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P02AtanValue.hi))) = N3.frac (628285324170) 1099511627776 := root129_rup_cert (628285324170 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082P02.g.lo = N3.frac (628285324167) (1099511627776) := by simp only [q11EdgeS005G035082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (628285324167 : Int) * 1099511627776 = (628285324167 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P02AtanValue.lo))) = q11EdgeS005G035082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082P02.g.hi = N3.frac (314142662085) (549755813888) := by simp only [q11EdgeS005G035082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (628285324170 : Int) * 549755813888 = (314142662085 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P02AtanValue.hi))) = q11EdgeS005G035082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082P02.l.lo = N3.frac (-887118732777) (2199023255552) := by simp only [q11EdgeS005G035082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-887118732777 : Int) * 2199023255552 = (-887118732777 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.lo) = q11EdgeS005G035082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082P02.l.hi = N3.frac (-443559366387) (1099511627776) := by simp only [q11EdgeS005G035082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-443559366387 : Int) * 1099511627776 = (-443559366387 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P02LogValue.hi) = q11EdgeS005G035082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082P02.a.lo = N3.frac (-651912349629) (549755813888) := by simp only [q11EdgeS005G035082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-651912349629 : Int) * 549755813888 = (-651912349629 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082P02AtanValue.lo = q11EdgeS005G035082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082P02.a.hi = N3.frac (-162978087407) (137438953472) := by simp only [q11EdgeS005G035082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-162978087407 : Int) * 137438953472 = (-162978087407 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082P02AtanValue.hi = q11EdgeS005G035082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082P02_exact : edge (q11EdgeS005G035082X - pinnedEdge 2) q11EdgeS005G035082Y = q11EdgeS005G035082P02 := by
  rw [q11EdgeS005G035082P02U_exact]
  exact q11EdgeS005G035082P02AtU_exact

end Li2Lean.P0.Q11Data
end
