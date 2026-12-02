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

def q11EdgeS005G035082P08U : Rat := ((-352175940439676655481 : Rat) / 257224193286442405000)
def q11EdgeS005G035082P08LogArgument : Rat := ((128192022960550155998659278154957967341361 : Rat) / 66164285611861082016257581382184025000000)
def q11EdgeS005G035082P08AtanArgument : Rat := ((-352175940439676655481 : Rat) / 64530070013750000000)
theorem q11EdgeS005G035082P08U_exact : q11EdgeS005G035082X - pinnedEdge 8 = q11EdgeS005G035082P08U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 32 - (40 : Int) * 257224193286442405000) * (257224193286442405000 : Int) = (-352175940439676655481 : Int) * 257224193286442405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X - pinnedEdge 8) = N3.frac (-352175940439676655481) (257224193286442405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082P08U = N3.frac (-352175940439676655481) (257224193286442405000) := by simp only [q11EdgeS005G035082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-352175940439676655481 : Int) * 257224193286442405000 = (-352175940439676655481 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X - pinnedEdge 8) = q11EdgeS005G035082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082P08LogArgument_exact : q11EdgeS005G035082P08U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082P08LogArgument := by
  have hBridge1 : q11EdgeS005G035082P08U = N3.frac (-352175940439676655481) (257224193286442405000) := by simp only [q11EdgeS005G035082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-352175940439676655481 : Int) * (-352175940439676655481 : Int) * (66164285611861082016257581382184025000000 : Int) = (124027893024570679073470215654957967341361 : Int) * 257224193286442405000 * 257224193286442405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P08U * q11EdgeS005G035082P08U) = N3.frac (124027893024570679073470215654957967341361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08U ^ 2) = (q11EdgeS005G035082P08U * q11EdgeS005G035082P08U) := pow_two q11EdgeS005G035082P08U
  have hBridge8 : (q11EdgeS005G035082P08U ^ 2) = N3.frac (124027893024570679073470215654957967341361) (66164285611861082016257581382184025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((124027893024570679073470215654957967341361 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 66164285611861082016257581382184025000000) * (66164285611861082016257581382184025000000 : Int) = (128192022960550155998659278154957967341361 : Int) * 66164285611861082016257581382184025000000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082P08U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (128192022960550155998659278154957967341361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082P08LogArgument = N3.frac (128192022960550155998659278154957967341361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128192022960550155998659278154957967341361 : Int) * 66164285611861082016257581382184025000000 = (128192022960550155998659278154957967341361 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082P08U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082P08AtanArgument_exact : q11EdgeS005G035082P08U / q11EdgeS005G035082Y = q11EdgeS005G035082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G035082P08U = N3.frac (-352175940439676655481) (257224193286442405000) := by simp only [q11EdgeS005G035082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-352175940439676655481 : Int) * 51444838657288481 * (64530070013750000000 : Int) = (-352175940439676655481 : Int) * 257224193286442405000 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P08U / q11EdgeS005G035082Y) = N3.frac (-352175940439676655481) (64530070013750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082P08AtanArgument = N3.frac (-352175940439676655481) (64530070013750000000) := by simp only [q11EdgeS005G035082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-352175940439676655481 : Int) * 64530070013750000000 = (-352175940439676655481 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P08U / q11EdgeS005G035082Y) = q11EdgeS005G035082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082P08LogK : Int := 1
def q11EdgeS005G035082P08LogDown : Rat := ((1065141250523 : Rat) / 1099511627776)
def q11EdgeS005G035082P08LogUp : Rat := ((266285312631 : Rat) / 274877906944)
def q11EdgeS005G035082P08LogY : Rat := ((-34370377253 : Rat) / 2164652878299)
theorem q11EdgeS005G035082P08LogK_exact : logRed q11EdgeS005G035082P08LogArgument = q11EdgeS005G035082P08LogK := by
  have hBridge1 : q11EdgeS005G035082P08LogArgument = N3.frac (128192022960550155998659278154957967341361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66164285611861082016257581382184025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (629659119436843427197407347090830412241 : Int) * 128192022960550155998659278154957967341361 + (-1219952358734417751319421930881504195616 : Int) * 66164285611861082016257581382184025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082P08LogArgument.num = (128192022960550155998659278154957967341361 : Int) ∧ q11EdgeS005G035082P08LogArgument.den = (66164285611861082016257581382184025000000 : Nat) := N3.canonical hInt2 (629659119436843427197407347090830412241) (-1219952358734417751319421930881504195616) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 128192022960550155998659278154957967341361 := by decide +kernel
  have hInt6 : (128192022960550155998659278154957967341361 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 128192022960550155998659278154957967341361 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (128192022960550155998659278154957967341361 : Int) * 1 * (132328571223722164032515162764368050000000 : Int) = (128192022960550155998659278154957967341361 : Int) * 66164285611861082016257581382184025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P08LogArgument / pow2z (1 : Int)) = N3.frac (128192022960550155998659278154957967341361) (132328571223722164032515162764368050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (128192022960550155998659278154957967341361 : Int) * 3 ≤ (4 : Int) * 132328571223722164032515162764368050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G035082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (132328571223722164032515162764368050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 132328571223722164032515162764368050000000 ≤ (128192022960550155998659278154957967341361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 128192022960550155998659278154957967341361 : Int) - (Nat.log2 66164285611861082016257581382184025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G035082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G035082P08LogDown_exact : rdn (q11EdgeS005G035082P08LogArgument / pow2z q11EdgeS005G035082P08LogK) = q11EdgeS005G035082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G035082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G035082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P08LogArgument = N3.frac (128192022960550155998659278154957967341361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (132328571223722164032515162764368050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (128192022960550155998659278154957967341361 : Int) * 1 * (132328571223722164032515162764368050000000 : Int) = (128192022960550155998659278154957967341361 : Int) * 66164285611861082016257581382184025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P08LogArgument / pow2z q11EdgeS005G035082P08LogK) = N3.frac (128192022960550155998659278154957967341361) (132328571223722164032515162764368050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132328571223722164032515162764368050000000 : Nat) := by decide +kernel
  have hInt17 : (1065141250523 : Int) * 132328571223722164032515162764368050000000 ≤ (128192022960550155998659278154957967341361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (128192022960550155998659278154957967341361 : Int) * 1099511627776 < ((1065141250523 : Int)+1) * 132328571223722164032515162764368050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G035082P08LogArgument / pow2z q11EdgeS005G035082P08LogK)) = N3.frac (1065141250523) 1099511627776 := root129_rdn_cert (1065141250523 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082P08LogDown = N3.frac (1065141250523) (1099511627776) := by simp only [q11EdgeS005G035082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1065141250523 : Int) * 1099511627776 = (1065141250523 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G035082P08LogArgument / pow2z q11EdgeS005G035082P08LogK)) = q11EdgeS005G035082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082P08LogUp_exact : rup (q11EdgeS005G035082P08LogArgument / pow2z q11EdgeS005G035082P08LogK) = q11EdgeS005G035082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G035082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G035082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P08LogArgument = N3.frac (128192022960550155998659278154957967341361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (132328571223722164032515162764368050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (128192022960550155998659278154957967341361 : Int) * 1 * (132328571223722164032515162764368050000000 : Int) = (128192022960550155998659278154957967341361 : Int) * 66164285611861082016257581382184025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P08LogArgument / pow2z q11EdgeS005G035082P08LogK) = N3.frac (128192022960550155998659278154957967341361) (132328571223722164032515162764368050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132328571223722164032515162764368050000000 : Nat) := by decide +kernel
  have hInt17 : ((1065141250524 : Int)-1) * 132328571223722164032515162764368050000000 < (128192022960550155998659278154957967341361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (128192022960550155998659278154957967341361 : Int) * 1099511627776 ≤ (1065141250524 : Int) * 132328571223722164032515162764368050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G035082P08LogArgument / pow2z q11EdgeS005G035082P08LogK)) = N3.frac (1065141250524) 1099511627776 := root129_rup_cert (1065141250524 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082P08LogUp = N3.frac (266285312631) (274877906944) := by simp only [q11EdgeS005G035082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1065141250524 : Int) * 274877906944 = (266285312631 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G035082P08LogArgument / pow2z q11EdgeS005G035082P08LogK)) = q11EdgeS005G035082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082P08LogY_exact : logCoordinate q11EdgeS005G035082P08LogDown = q11EdgeS005G035082P08LogY := by
  have hBridge1 : q11EdgeS005G035082P08LogDown = N3.frac (1065141250523) (1099511627776) := by simp only [q11EdgeS005G035082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1065141250523 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-34370377253 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082P08LogDown - (1 : Rat)) = N3.frac (-34370377253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1065141250523 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2164652878299 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P08LogDown + (1 : Rat)) = N3.frac (2164652878299) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-34370377253 : Int) * 1099511627776 * (2164652878299 : Int) = (-34370377253 : Int) * 1099511627776 * (2164652878299 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082P08LogDown - (1 : Rat)) / (q11EdgeS005G035082P08LogDown + (1 : Rat))) = N3.frac (-34370377253) (2164652878299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082P08LogDown = ((q11EdgeS005G035082P08LogDown - (1 : Rat)) / (q11EdgeS005G035082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082P08LogDown = N3.frac (-34370377253) (2164652878299) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-34370377253 : Int) * 2164652878299 = (-34370377253 : Int) * 2164652878299 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082P08LogDown = q11EdgeS005G035082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082P08LogH0 : Rat := ((289906937230765184927661560721681121995981933547968480299436337913078292617957327481981045471795565759812611110081123884582884 : Rat) / 289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795)
def q11EdgeS005G035082P08LogH1 : Rat := ((20624813349762536437819989988935382177206992919667453183561681864624702120361853007220036998734856121 : Rat) / 61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795)
def q11EdgeS005G035082P08LogH2 : Rat := ((2641053905714636850075466326603375674070919299919120810788870746863256093984 : Rat) / 13202891493484336226378385785348403612142177521895006943220112693839113625795)
def q11EdgeS005G035082P08LogH3 : Rat := ((80521091217316091613506191035707041238188646607085 : Rat) / 563537113730959140282038711657424160716181749554559)
def q11EdgeS005G035082P08LogH4 : Rat := ((1909391660159341489440796 : Rat) / 17180980972936532785489137)
def q11EdgeS005G035082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P08LogP1 : Rat := ((1181322832513539826009 : Rat) / 4685722083528145305133401)
def q11EdgeS005G035082P08LogP2 : Rat := ((1395523634617812867475201427873353992868081 : Rat) / 21955991444063343127871638116523019248682405826801)
def q11EdgeS005G035082P08LogP3 : Rat := ((1648563932886304898764924549721130592585739821710131743629718729 : Rat) / 102879673975202619945805603522195352821887097573207846310806072939006080201)
def q11EdgeS005G035082P08LogP4 : Rat := ((1947486214776910872283599742233554514131026442985035807933321024761794078212268622561 : Rat) / 482065560291782727483175781185135934003822091032718268692573276022386800163026232243747956409893601)
def q11EdgeS005G035082P08LogP5 : Rat := ((2300609931521332331749113168752832856190465010922432885608312307533457126804259977944314578951146031989049 : Rat) / 2258825241567574912040495274278785220270159790072031075296574763317318945753150647527554398715882807074869065050729521267001)
def q11EdgeS005G035082P08LogP6 : Rat := ((2717763040813561202503068292317896261018949298593709269030652006546151010321856379654755955978980906520199584645574971653375441 : Rat) / 10584227317243983248555666373025577414860048739552300122074984553123846181772983652333980865178602675295457430271677195603681716511979598446844200401)
theorem q11EdgeS005G035082P08LogH6_exact : hsum (q11EdgeS005G035082P08LogY ^ 2) 6 0 = q11EdgeS005G035082P08LogH6 := by
  have hBridge1 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge8 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082P08LogH5_exact : hsum (q11EdgeS005G035082P08LogY ^ 2) 5 1 = q11EdgeS005G035082P08LogH5 := by
  have hBridge1 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge8 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1181322832513539826009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4685722083528145305133401 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH6)) = q11EdgeS005G035082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P08LogY ^ 2) 5 0 q11EdgeS005G035082P08LogH6 q11EdgeS005G035082P08LogH5 q11EdgeS005G035082P08LogH6_exact hBridge32
theorem q11EdgeS005G035082P08LogH4_exact : hsum (q11EdgeS005G035082P08LogY ^ 2) 4 2 = q11EdgeS005G035082P08LogH4 := by
  have hBridge1 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge8 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P08LogH4 = N3.frac (1909391660159341489440796) (17180980972936532785489137) := by simp only [q11EdgeS005G035082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51542942918809598356467411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1181322832513539826009 : Int) * (1 : Int) * (51542942918809598356467411 : Int) = (1181322832513539826009 : Int) * 4685722083528145305133401 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH5) = N3.frac (1181322832513539826009) (51542942918809598356467411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51542942918809598356467411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17180980972936532785489137 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51542942918809598356467411 + (1181322832513539826009 : Int) * 9) * (17180980972936532785489137 : Int) = (1909391660159341489440796 : Int) * 9 * 51542942918809598356467411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH5)) = N3.frac (1909391660159341489440796) (17180980972936532785489137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17180980972936532785489137 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17180980972936532785489137 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1909391660159341489440796 : Int) * 17180980972936532785489137 = (1909391660159341489440796 : Int) * 17180980972936532785489137 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH5)) = q11EdgeS005G035082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P08LogY ^ 2) 4 1 q11EdgeS005G035082P08LogH5 q11EdgeS005G035082P08LogH4 q11EdgeS005G035082P08LogH5_exact hBridge32
theorem q11EdgeS005G035082P08LogH3_exact : hsum (q11EdgeS005G035082P08LogY ^ 2) 3 3 = q11EdgeS005G035082P08LogH3 := by
  have hBridge1 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge8 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P08LogH3 = N3.frac (80521091217316091613506191035707041238188646607085) (563537113730959140282038711657424160716181749554559) := by simp only [q11EdgeS005G035082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P08LogH4 = N3.frac (1909391660159341489440796) (17180980972936532785489137) := by simp only [q11EdgeS005G035082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17180980972936532785489137 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (80505301961565591468862673093917737245168821364937 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1181322832513539826009 : Int) * (1909391660159341489440796 : Int) * (80505301961565591468862673093917737245168821364937 : Int) = (2255607964357163520502563112757713288546463164 : Int) * 4685722083528145305133401 * 17180980972936532785489137 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH4) = N3.frac (2255607964357163520502563112757713288546463164) (80505301961565591468862673093917737245168821364937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (80505301961565591468862673093917737245168821364937 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (563537113730959140282038711657424160716181749554559 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 80505301961565591468862673093917737245168821364937 + (2255607964357163520502563112757713288546463164 : Int) * 7) * (563537113730959140282038711657424160716181749554559 : Int) = (80521091217316091613506191035707041238188646607085 : Int) * 7 * 80505301961565591468862673093917737245168821364937 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH4)) = N3.frac (80521091217316091613506191035707041238188646607085) (563537113730959140282038711657424160716181749554559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563537113730959140282038711657424160716181749554559 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (563537113730959140282038711657424160716181749554559 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (80521091217316091613506191035707041238188646607085 : Int) * 563537113730959140282038711657424160716181749554559 = (80521091217316091613506191035707041238188646607085 : Int) * 563537113730959140282038711657424160716181749554559 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH4)) = q11EdgeS005G035082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P08LogY ^ 2) 3 2 q11EdgeS005G035082P08LogH4 q11EdgeS005G035082P08LogH3 q11EdgeS005G035082P08LogH4_exact hBridge32
theorem q11EdgeS005G035082P08LogH2_exact : hsum (q11EdgeS005G035082P08LogY ^ 2) 2 4 = q11EdgeS005G035082P08LogH2 := by
  have hBridge1 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge8 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P08LogH2 = N3.frac (2641053905714636850075466326603375674070919299919120810788870746863256093984) (13202891493484336226378385785348403612142177521895006943220112693839113625795) := by simp only [q11EdgeS005G035082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P08LogH3 = N3.frac (80521091217316091613506191035707041238188646607085) (563537113730959140282038711657424160716181749554559) := by simp only [q11EdgeS005G035082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (563537113730959140282038711657424160716181749554559 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2640578298696867245275677157069680722428435504379001388644022538767822725159 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1181322832513539826009 : Int) * (80521091217316091613506191035707041238188646607085 : Int) * (2640578298696867245275677157069680722428435504379001388644022538767822725159 : Int) = (95121403553920959957833906738990328496759108023884428969641619086673765 : Int) * 4685722083528145305133401 * 563537113730959140282038711657424160716181749554559 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH3) = N3.frac (95121403553920959957833906738990328496759108023884428969641619086673765) (2640578298696867245275677157069680722428435504379001388644022538767822725159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2640578298696867245275677157069680722428435504379001388644022538767822725159 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13202891493484336226378385785348403612142177521895006943220112693839113625795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2640578298696867245275677157069680722428435504379001388644022538767822725159 + (95121403553920959957833906738990328496759108023884428969641619086673765 : Int) * 5) * (13202891493484336226378385785348403612142177521895006943220112693839113625795 : Int) = (2641053905714636850075466326603375674070919299919120810788870746863256093984 : Int) * 5 * 2640578298696867245275677157069680722428435504379001388644022538767822725159 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH3)) = N3.frac (2641053905714636850075466326603375674070919299919120810788870746863256093984) (13202891493484336226378385785348403612142177521895006943220112693839113625795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13202891493484336226378385785348403612142177521895006943220112693839113625795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13202891493484336226378385785348403612142177521895006943220112693839113625795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2641053905714636850075466326603375674070919299919120810788870746863256093984 : Int) * 13202891493484336226378385785348403612142177521895006943220112693839113625795 = (2641053905714636850075466326603375674070919299919120810788870746863256093984 : Int) * 13202891493484336226378385785348403612142177521895006943220112693839113625795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH3)) = q11EdgeS005G035082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P08LogY ^ 2) 2 3 q11EdgeS005G035082P08LogH3 q11EdgeS005G035082P08LogH2 q11EdgeS005G035082P08LogH3_exact hBridge32
theorem q11EdgeS005G035082P08LogH1_exact : hsum (q11EdgeS005G035082P08LogY ^ 2) 1 5 = q11EdgeS005G035082P08LogH1 := by
  have hBridge1 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge8 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P08LogH1 = N3.frac (20624813349762536437819989988935382177206992919667453183561681864624702120361853007220036998734856121) (61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795) := by simp only [q11EdgeS005G035082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P08LogH2 = N3.frac (2641053905714636850075466326603375674070919299919120810788870746863256093984) (13202891493484336226378385785348403612142177521895006943220112693839113625795) := by simp only [q11EdgeS005G035082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13202891493484336226378385785348403612142177521895006943220112693839113625795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1181322832513539826009 : Int) * (2641053905714636850075466326603375674070919299919120810788870746863256093984 : Int) * (61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 : Int) = (3119937280719762150803793793456111487936803267838356157158390333711224499064183459707752311629856 : Int) * 4685722083528145305133401 * 13202891493484336226378385785348403612142177521895006943220112693839113625795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH2) = N3.frac (3119937280719762150803793793456111487936803267838356157158390333711224499064183459707752311629856) (61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 + (3119937280719762150803793793456111487936803267838356157158390333711224499064183459707752311629856 : Int) * 3) * (61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 : Int) = (20624813349762536437819989988935382177206992919667453183561681864624702120361853007220036998734856121 : Int) * 3 * 61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH2)) = N3.frac (20624813349762536437819989988935382177206992919667453183561681864624702120361853007220036998734856121) (61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20624813349762536437819989988935382177206992919667453183561681864624702120361853007220036998734856121 : Int) * 61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 = (20624813349762536437819989988935382177206992919667453183561681864624702120361853007220036998734856121 : Int) * 61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH2)) = q11EdgeS005G035082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P08LogY ^ 2) 1 4 q11EdgeS005G035082P08LogH2 q11EdgeS005G035082P08LogH1 q11EdgeS005G035082P08LogH2_exact hBridge32
theorem q11EdgeS005G035082P08LogH0_exact : hsum (q11EdgeS005G035082P08LogY ^ 2) 0 6 = q11EdgeS005G035082P08LogH0 := by
  have hBridge1 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge8 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P08LogH0 = N3.frac (289906937230765184927661560721681121995981933547968480299436337913078292617957327481981045471795565759812611110081123884582884) (289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795) := by simp only [q11EdgeS005G035082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P08LogH1 = N3.frac (20624813349762536437819989988935382177206992919667453183561681864624702120361853007220036998734856121) (61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795) := by simp only [q11EdgeS005G035082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1181322832513539826009 : Int) * (20624813349762536437819989988935382177206992919667453183561681864624702120361853007220036998734856121 : Int) * (289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 : Int) = (24364562926404549131333855903685394644760488724492303042576620689027912969661049278230969923938851871081095237501988651089 : Int) * 4685722083528145305133401 * 61865080237445450027007558585425778197157168349198844482213570422872972687588366471280987739269678795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH1) = N3.frac (24364562926404549131333855903685394644760488724492303042576620689027912969661049278230969923938851871081095237501988651089) (289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 + (24364562926404549131333855903685394644760488724492303042576620689027912969661049278230969923938851871081095237501988651089 : Int) * 1) * (289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 : Int) = (289906937230765184927661560721681121995981933547968480299436337913078292617957327481981045471795565759812611110081123884582884 : Int) * 1 * 289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH1)) = N3.frac (289906937230765184927661560721681121995981933547968480299436337913078292617957327481981045471795565759812611110081123884582884) (289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (289906937230765184927661560721681121995981933547968480299436337913078292617957327481981045471795565759812611110081123884582884 : Int) * 289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 = (289906937230765184927661560721681121995981933547968480299436337913078292617957327481981045471795565759812611110081123884582884 : Int) * 289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P08LogY ^ 2) * q11EdgeS005G035082P08LogH1)) = q11EdgeS005G035082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P08LogY ^ 2) 0 5 q11EdgeS005G035082P08LogH1 q11EdgeS005G035082P08LogH0 q11EdgeS005G035082P08LogH1_exact hBridge32
theorem q11EdgeS005G035082P08LogP0_exact : (q11EdgeS005G035082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P08LogP0 := by
  have hBridge1 : q11EdgeS005G035082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082P08LogP1_exact : (q11EdgeS005G035082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P08LogP1 := by
  have hBridge1 : q11EdgeS005G035082P08LogP1 = N3.frac (1181322832513539826009) (4685722083528145305133401) := by simp only [q11EdgeS005G035082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge10 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1181322832513539826009 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 1 * 4685722083528145305133401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P08LogP0 * (q11EdgeS005G035082P08LogY ^ 2)) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1181322832513539826009 : Int) * 4685722083528145305133401 = (1181322832513539826009 : Int) * 4685722083528145305133401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P08LogP0 * (q11EdgeS005G035082P08LogY ^ 2)) = q11EdgeS005G035082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P08LogY ^ 2) 0 q11EdgeS005G035082P08LogP0 q11EdgeS005G035082P08LogP1 q11EdgeS005G035082P08LogP0_exact hBridge19
theorem q11EdgeS005G035082P08LogP2_exact : (q11EdgeS005G035082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P08LogP2 := by
  have hBridge1 : q11EdgeS005G035082P08LogP2 = N3.frac (1395523634617812867475201427873353992868081) (21955991444063343127871638116523019248682405826801) := by simp only [q11EdgeS005G035082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P08LogP1 = N3.frac (1181322832513539826009) (4685722083528145305133401) := by simp only [q11EdgeS005G035082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge10 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge9.trans hBridge8
  have hInt11 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21955991444063343127871638116523019248682405826801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1181322832513539826009 : Int) * (1181322832513539826009 : Int) * (21955991444063343127871638116523019248682405826801 : Int) = (1395523634617812867475201427873353992868081 : Int) * 4685722083528145305133401 * 4685722083528145305133401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P08LogP1 * (q11EdgeS005G035082P08LogY ^ 2)) = N3.frac (1395523634617812867475201427873353992868081) (21955991444063343127871638116523019248682405826801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21955991444063343127871638116523019248682405826801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21955991444063343127871638116523019248682405826801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1395523634617812867475201427873353992868081 : Int) * 21955991444063343127871638116523019248682405826801 = (1395523634617812867475201427873353992868081 : Int) * 21955991444063343127871638116523019248682405826801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P08LogP1 * (q11EdgeS005G035082P08LogY ^ 2)) = q11EdgeS005G035082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P08LogY ^ 2) 1 q11EdgeS005G035082P08LogP1 q11EdgeS005G035082P08LogP2 q11EdgeS005G035082P08LogP1_exact hBridge19
theorem q11EdgeS005G035082P08LogP3_exact : (q11EdgeS005G035082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P08LogP3 := by
  have hBridge1 : q11EdgeS005G035082P08LogP3 = N3.frac (1648563932886304898764924549721130592585739821710131743629718729) (102879673975202619945805603522195352821887097573207846310806072939006080201) := by simp only [q11EdgeS005G035082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P08LogP2 = N3.frac (1395523634617812867475201427873353992868081) (21955991444063343127871638116523019248682405826801) := by simp only [q11EdgeS005G035082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge10 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge9.trans hBridge8
  have hInt11 : (21955991444063343127871638116523019248682405826801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (102879673975202619945805603522195352821887097573207846310806072939006080201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1395523634617812867475201427873353992868081 : Int) * (1181322832513539826009 : Int) * (102879673975202619945805603522195352821887097573207846310806072939006080201 : Int) = (1648563932886304898764924549721130592585739821710131743629718729 : Int) * 21955991444063343127871638116523019248682405826801 * 4685722083528145305133401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P08LogP2 * (q11EdgeS005G035082P08LogY ^ 2)) = N3.frac (1648563932886304898764924549721130592585739821710131743629718729) (102879673975202619945805603522195352821887097573207846310806072939006080201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102879673975202619945805603522195352821887097573207846310806072939006080201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (102879673975202619945805603522195352821887097573207846310806072939006080201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1648563932886304898764924549721130592585739821710131743629718729 : Int) * 102879673975202619945805603522195352821887097573207846310806072939006080201 = (1648563932886304898764924549721130592585739821710131743629718729 : Int) * 102879673975202619945805603522195352821887097573207846310806072939006080201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P08LogP2 * (q11EdgeS005G035082P08LogY ^ 2)) = q11EdgeS005G035082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P08LogY ^ 2) 2 q11EdgeS005G035082P08LogP2 q11EdgeS005G035082P08LogP3 q11EdgeS005G035082P08LogP2_exact hBridge19
theorem q11EdgeS005G035082P08LogP4_exact : (q11EdgeS005G035082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P08LogP4 := by
  have hBridge1 : q11EdgeS005G035082P08LogP4 = N3.frac (1947486214776910872283599742233554514131026442985035807933321024761794078212268622561) (482065560291782727483175781185135934003822091032718268692573276022386800163026232243747956409893601) := by simp only [q11EdgeS005G035082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P08LogP3 = N3.frac (1648563932886304898764924549721130592585739821710131743629718729) (102879673975202619945805603522195352821887097573207846310806072939006080201) := by simp only [q11EdgeS005G035082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge10 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge9.trans hBridge8
  have hInt11 : (102879673975202619945805603522195352821887097573207846310806072939006080201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (482065560291782727483175781185135934003822091032718268692573276022386800163026232243747956409893601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1648563932886304898764924549721130592585739821710131743629718729 : Int) * (1181322832513539826009 : Int) * (482065560291782727483175781185135934003822091032718268692573276022386800163026232243747956409893601 : Int) = (1947486214776910872283599742233554514131026442985035807933321024761794078212268622561 : Int) * 102879673975202619945805603522195352821887097573207846310806072939006080201 * 4685722083528145305133401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P08LogP3 * (q11EdgeS005G035082P08LogY ^ 2)) = N3.frac (1947486214776910872283599742233554514131026442985035807933321024761794078212268622561) (482065560291782727483175781185135934003822091032718268692573276022386800163026232243747956409893601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (482065560291782727483175781185135934003822091032718268692573276022386800163026232243747956409893601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (482065560291782727483175781185135934003822091032718268692573276022386800163026232243747956409893601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1947486214776910872283599742233554514131026442985035807933321024761794078212268622561 : Int) * 482065560291782727483175781185135934003822091032718268692573276022386800163026232243747956409893601 = (1947486214776910872283599742233554514131026442985035807933321024761794078212268622561 : Int) * 482065560291782727483175781185135934003822091032718268692573276022386800163026232243747956409893601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P08LogP3 * (q11EdgeS005G035082P08LogY ^ 2)) = q11EdgeS005G035082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P08LogY ^ 2) 3 q11EdgeS005G035082P08LogP3 q11EdgeS005G035082P08LogP4 q11EdgeS005G035082P08LogP3_exact hBridge19
theorem q11EdgeS005G035082P08LogP5_exact : (q11EdgeS005G035082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P08LogP5 := by
  have hBridge1 : q11EdgeS005G035082P08LogP5 = N3.frac (2300609931521332331749113168752832856190465010922432885608312307533457126804259977944314578951146031989049) (2258825241567574912040495274278785220270159790072031075296574763317318945753150647527554398715882807074869065050729521267001) := by simp only [q11EdgeS005G035082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P08LogP4 = N3.frac (1947486214776910872283599742233554514131026442985035807933321024761794078212268622561) (482065560291782727483175781185135934003822091032718268692573276022386800163026232243747956409893601) := by simp only [q11EdgeS005G035082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge10 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge9.trans hBridge8
  have hInt11 : (482065560291782727483175781185135934003822091032718268692573276022386800163026232243747956409893601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2258825241567574912040495274278785220270159790072031075296574763317318945753150647527554398715882807074869065050729521267001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1947486214776910872283599742233554514131026442985035807933321024761794078212268622561 : Int) * (1181322832513539826009 : Int) * (2258825241567574912040495274278785220270159790072031075296574763317318945753150647527554398715882807074869065050729521267001 : Int) = (2300609931521332331749113168752832856190465010922432885608312307533457126804259977944314578951146031989049 : Int) * 482065560291782727483175781185135934003822091032718268692573276022386800163026232243747956409893601 * 4685722083528145305133401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P08LogP4 * (q11EdgeS005G035082P08LogY ^ 2)) = N3.frac (2300609931521332331749113168752832856190465010922432885608312307533457126804259977944314578951146031989049) (2258825241567574912040495274278785220270159790072031075296574763317318945753150647527554398715882807074869065050729521267001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2258825241567574912040495274278785220270159790072031075296574763317318945753150647527554398715882807074869065050729521267001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2258825241567574912040495274278785220270159790072031075296574763317318945753150647527554398715882807074869065050729521267001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2300609931521332331749113168752832856190465010922432885608312307533457126804259977944314578951146031989049 : Int) * 2258825241567574912040495274278785220270159790072031075296574763317318945753150647527554398715882807074869065050729521267001 = (2300609931521332331749113168752832856190465010922432885608312307533457126804259977944314578951146031989049 : Int) * 2258825241567574912040495274278785220270159790072031075296574763317318945753150647527554398715882807074869065050729521267001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P08LogP4 * (q11EdgeS005G035082P08LogY ^ 2)) = q11EdgeS005G035082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P08LogY ^ 2) 4 q11EdgeS005G035082P08LogP4 q11EdgeS005G035082P08LogP5 q11EdgeS005G035082P08LogP4_exact hBridge19
theorem q11EdgeS005G035082P08LogP6_exact : (q11EdgeS005G035082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P08LogP6 := by
  have hBridge1 : q11EdgeS005G035082P08LogP6 = N3.frac (2717763040813561202503068292317896261018949298593709269030652006546151010321856379654755955978980906520199584645574971653375441) (10584227317243983248555666373025577414860048739552300122074984553123846181772983652333980865178602675295457430271677195603681716511979598446844200401) := by simp only [q11EdgeS005G035082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P08LogP5 = N3.frac (2300609931521332331749113168752832856190465010922432885608312307533457126804259977944314578951146031989049) (2258825241567574912040495274278785220270159790072031075296574763317318945753150647527554398715882807074869065050729521267001) := by simp only [q11EdgeS005G035082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge10 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge9.trans hBridge8
  have hInt11 : (2258825241567574912040495274278785220270159790072031075296574763317318945753150647527554398715882807074869065050729521267001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10584227317243983248555666373025577414860048739552300122074984553123846181772983652333980865178602675295457430271677195603681716511979598446844200401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2300609931521332331749113168752832856190465010922432885608312307533457126804259977944314578951146031989049 : Int) * (1181322832513539826009 : Int) * (10584227317243983248555666373025577414860048739552300122074984553123846181772983652333980865178602675295457430271677195603681716511979598446844200401 : Int) = (2717763040813561202503068292317896261018949298593709269030652006546151010321856379654755955978980906520199584645574971653375441 : Int) * 2258825241567574912040495274278785220270159790072031075296574763317318945753150647527554398715882807074869065050729521267001 * 4685722083528145305133401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P08LogP5 * (q11EdgeS005G035082P08LogY ^ 2)) = N3.frac (2717763040813561202503068292317896261018949298593709269030652006546151010321856379654755955978980906520199584645574971653375441) (10584227317243983248555666373025577414860048739552300122074984553123846181772983652333980865178602675295457430271677195603681716511979598446844200401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10584227317243983248555666373025577414860048739552300122074984553123846181772983652333980865178602675295457430271677195603681716511979598446844200401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10584227317243983248555666373025577414860048739552300122074984553123846181772983652333980865178602675295457430271677195603681716511979598446844200401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2717763040813561202503068292317896261018949298593709269030652006546151010321856379654755955978980906520199584645574971653375441 : Int) * 10584227317243983248555666373025577414860048739552300122074984553123846181772983652333980865178602675295457430271677195603681716511979598446844200401 = (2717763040813561202503068292317896261018949298593709269030652006546151010321856379654755955978980906520199584645574971653375441 : Int) * 10584227317243983248555666373025577414860048739552300122074984553123846181772983652333980865178602675295457430271677195603681716511979598446844200401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P08LogP5 * (q11EdgeS005G035082P08LogY ^ 2)) = q11EdgeS005G035082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P08LogY ^ 2) 5 q11EdgeS005G035082P08LogP5 q11EdgeS005G035082P08LogP6 q11EdgeS005G035082P08LogP5_exact hBridge19
def q11EdgeS005G035082P08LogPositive : QI := ⟨((181801084923 : Rat) / 274877906944), ((363602169847 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082P08LogPositive_exact : logPos q11EdgeS005G035082P08LogArgument q11EdgeS005G035082P08LogK = q11EdgeS005G035082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082P08LogArgument q11EdgeS005G035082P08LogK q11EdgeS005G035082P08LogDown q11EdgeS005G035082P08LogUp q11EdgeS005G035082P08LogY q11EdgeS005G035082P08LogH0 q11EdgeS005G035082P08LogP6 q11EdgeS005G035082P08LogPositive
    q11EdgeS005G035082P08LogDown_exact q11EdgeS005G035082P08LogUp_exact q11EdgeS005G035082P08LogY_exact q11EdgeS005G035082P08LogH0_exact q11EdgeS005G035082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P08LogDown = N3.frac (1065141250523) (1099511627776) := by simp only [q11EdgeS005G035082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P08LogUp = N3.frac (266285312631) (274877906944) := by simp only [q11EdgeS005G035082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P08LogY = N3.frac (-34370377253) (2164652878299) := by simp only [q11EdgeS005G035082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082P08LogH0 = N3.frac (289906937230765184927661560721681121995981933547968480299436337913078292617957327481981045471795565759812611110081123884582884) (289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795) := by simp only [q11EdgeS005G035082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P08LogP6 = N3.frac (2717763040813561202503068292317896261018949298593709269030652006546151010321856379654755955978980906520199584645574971653375441) (10584227317243983248555666373025577414860048739552300122074984553123846181772983652333980865178602675295457430271677195603681716511979598446844200401) := by simp only [q11EdgeS005G035082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1065141250523 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2164652878299 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-34370377253 : Int) * 1 < (0 : Int) * 2164652878299 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G035082P08LogY) = N3.frac (34370377253) (2164652878299) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34370377253) (2164652878299))
  have hInt18 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-34370377253 : Int) * (289906937230765184927661560721681121995981933547968480299436337913078292617957327481981045471795565759812611110081123884582884 : Int) * (627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705 : Int) = (-9964210800883190523822037357110947099370215406216053439644725337329287639804318347811353092660960966457329030440467339347342553626737652 : Int) * 2164652878299 * 289882572667838780378530226865777436601337173059243987996393761292389264704987666432702814501871626907941530014843621895931795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogH0) = N3.frac (-9964210800883190523822037357110947099370215406216053439644725337329287639804318347811353092660960966457329030440467339347342553626737652) (627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-9964210800883190523822037357110947099370215406216053439644725337329287639804318347811353092660960966457329030440467339347342553626737652 : Int) * (627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705 : Int) = (-19928421601766381047644074714221894198740430812432106879289450674658575279608636695622706185321921932914658060880934678694685107253475304 : Int) * 1 * 627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogH0)) = N3.frac (-19928421601766381047644074714221894198740430812432106879289450674658575279608636695622706185321921932914658060880934678694685107253475304) (627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10584227317243983248555666373025577414860048739552300122074984553123846181772983652333980865178602675295457430271677195603681716511979598446844200401 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22911178126843091335025763548895781964223252118335313463895504381225497909188230214021825209053652543785213626677412135001710056529137592492327528351239819997899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34370377253 : Int) * (2717763040813561202503068292317896261018949298593709269030652006546151010321856379654755955978980906520199584645574971653375441 : Int) * (22911178126843091335025763548895781964223252118335313463895504381225497909188230214021825209053652543785213626677412135001710056529137592492327528351239819997899 : Int) = (93410540997022534568434785096988576294539445574345529949186379085552635779869300720018756102646234695583187189122318072821295058015243573 : Int) * 2164652878299 * 10584227317243983248555666373025577414860048739552300122074984553123846181772983652333980865178602675295457430271677195603681716511979598446844200401 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G035082P08LogY) * q11EdgeS005G035082P08LogP6) = N3.frac (93410540997022534568434785096988576294539445574345529949186379085552635779869300720018756102646234695583187189122318072821295058015243573) (22911178126843091335025763548895781964223252118335313463895504381225497909188230214021825209053652543785213626677412135001710056529137592492327528351239819997899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2164652878299 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-34370377253 : Int) * (-34370377253 : Int) * (4685722083528145305133401 : Int) = (1181322832513539826009 : Int) * 2164652878299 * 2164652878299 := by decide +kernel
  have hBridge37 : (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) = N3.frac (1181322832513539826009) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G035082P08LogY ^ 2) = (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogY) := pow_two q11EdgeS005G035082P08LogY
  have hBridge39 : (q11EdgeS005G035082P08LogY ^ 2) = N3.frac (1181322832513539826009) (4685722083528145305133401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4685722083528145305133401 - (1181322832513539826009 : Int) * 1) * (4685722083528145305133401 : Int) = (4684540760695631765307392 : Int) * 1 * 4685722083528145305133401 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G035082P08LogY ^ 2)) = N3.frac (4684540760695631765307392) (4685722083528145305133401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22911178126843091335025763548895781964223252118335313463895504381225497909188230214021825209053652543785213626677412135001710056529137592492327528351239819997899 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4685722083528145305133401 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (22905401963135864936007425964699609429739292824162284344131304105775882485404698294451113597366875566195322817027945741766757541886576653078994438567481686622208 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4684540760695631765307392 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (93410540997022534568434785096988576294539445574345529949186379085552635779869300720018756102646234695583187189122318072821295058015243573 : Int) * 4685722083528145305133401 * (22905401963135864936007425964699609429739292824162284344131304105775882485404698294451113597366875566195322817027945741766757541886576653078994438567481686622208 : Int) = (93410540997022534568434785096988576294539445574345529949186379085552635779869300720018756102646234695583187189122318072821295058015243573 : Int) * 22911178126843091335025763548895781964223252118335313463895504381225497909188230214021825209053652543785213626677412135001710056529137592492327528351239819997899 * (4684540760695631765307392 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G035082P08LogY) * q11EdgeS005G035082P08LogP6) / ((1 : Rat) - (q11EdgeS005G035082P08LogY ^ 2))) = N3.frac (93410540997022534568434785096988576294539445574345529949186379085552635779869300720018756102646234695583187189122318072821295058015243573) (22905401963135864936007425964699609429739292824162284344131304105775882485404698294451113597366875566195322817027945741766757541886576653078994438567481686622208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (22905401963135864936007425964699609429739292824162284344131304105775882485404698294451113597366875566195322817027945741766757541886576653078994438567481686622208 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (11452700981567932468003712982349804714869646412081142172065652052887941242702349147225556798683437783097661408513972870883378770943288326539497219283740843311104 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (93410540997022534568434785096988576294539445574345529949186379085552635779869300720018756102646234695583187189122318072821295058015243573 : Int) * (11452700981567932468003712982349804714869646412081142172065652052887941242702349147225556798683437783097661408513972870883378770943288326539497219283740843311104 : Int) = (93410540997022534568434785096988576294539445574345529949186379085552635779869300720018756102646234695583187189122318072821295058015243573 : Int) * 1 * 22905401963135864936007425964699609429739292824162284344131304105775882485404698294451113597366875566195322817027945741766757541886576653078994438567481686622208 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G035082P08LogY) * q11EdgeS005G035082P08LogP6) / ((1 : Rat) - (q11EdgeS005G035082P08LogY ^ 2)))) = N3.frac (93410540997022534568434785096988576294539445574345529949186379085552635779869300720018756102646234695583187189122318072821295058015243573) (11452700981567932468003712982349804714869646412081142172065652052887941242702349147225556798683437783097661408513972870883378770943288326539497219283740843311104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G035082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G035082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G035082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G035082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((266285312631 : Int) * 1099511627776 - (1065141250523 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G035082P08LogUp - q11EdgeS005G035082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1065141250523 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1065141250523 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1065141250523 : Int) = (1 : Int) * 1099511627776 * (1065141250523 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P08LogUp - q11EdgeS005G035082P08LogDown) / q11EdgeS005G035082P08LogDown) = N3.frac (1) (1065141250523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11452700981567932468003712982349804714869646412081142172065652052887941242702349147225556798683437783097661408513972870883378770943288326539497219283740843311104 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-19928421601766381047644074714221894198740430812432106879289450674658575279608636695622706185321921932914658060880934678694685107253475304 : Int) * 11452700981567932468003712982349804714869646412081142172065652052887941242702349147225556798683437783097661408513972870883378770943288326539497219283740843311104 - (93410540997022534568434785096988576294539445574345529949186379085552635779869300720018756102646234695583187189122318072821295058015243573 : Int) * 627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705) * (629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720 : Int) = (-20004750704957559238720898031919804077969237429994323494516109772974764939301516057549802666285158371223057139034947989474115774509890445338145959641253375678051 : Int) * 627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705 * 11452700981567932468003712982349804714869646412081142172065652052887941242702349147225556798683437783097661408513972870883378770943288326539497219283740843311104 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P08LogY) * q11EdgeS005G035082P08LogP6) / ((1 : Rat) - (q11EdgeS005G035082P08LogY ^ 2))))) = N3.frac (-20004750704957559238720898031919804077969237429994323494516109772974764939301516057549802666285158371223057139034947989474115774509890445338145959641253375678051) (629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G035082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (60071807287810925077457829859661031657965712801405221887932859698184658846724434194317400353201778227841508623911715307100852241695485874144777971325468672000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-20004750704957559238720898031919804077969237429994323494516109772974764939301516057549802666285158371223057139034947989474115774509890445338145959641253375678051 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720) * (60071807287810925077457829859661031657965712801405221887932859698184658846724434194317400353201778227841508623911715307100852241695485874144777971325468672000000000000000000000 : Int) = (39730802157343733000652296192611246067509022065264329451409685105733474037688736519964571202415720193113757117152669715863084001285267384185121196021754122130078518404847662349 : Int) * 629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P08LogY) * q11EdgeS005G035082P08LogP6) / ((1 : Rat) - (q11EdgeS005G035082P08LogY ^ 2))))) + ((q11EdgeS005G035082P08LogK : Rat) * L2.lo)) = N3.frac (39730802157343733000652296192611246067509022065264329451409685105733474037688736519964571202415720193113757117152669715863084001285267384185121196021754122130078518404847662349) (60071807287810925077457829859661031657965712801405221887932859698184658846724434194317400353201778227841508623911715307100852241695485874144777971325468672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11452700981567932468003712982349804714869646412081142172065652052887941242702349147225556798683437783097661408513972870883378770943288326539497219283740843311104 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-19928421601766381047644074714221894198740430812432106879289450674658575279608636695622706185321921932914658060880934678694685107253475304 : Int) * 11452700981567932468003712982349804714869646412081142172065652052887941242702349147225556798683437783097661408513972870883378770943288326539497219283740843311104 + (93410540997022534568434785096988576294539445574345529949186379085552635779869300720018756102646234695583187189122318072821295058015243573 : Int) * 627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705) * (629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720 : Int) = (-20004750704957559238710622872410131599166709603633654751123710433961586931007105555850391876349372748143855075863656903657601623919086990350135617184871698885021 : Int) * 627495145294156243214079180328178585679414503854876377865305161413737155966379763244845452993554695108877490447829146331410819485339616705 * 11452700981567932468003712982349804714869646412081142172065652052887941242702349147225556798683437783097661408513972870883378770943288326539497219283740843311104 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P08LogY) * q11EdgeS005G035082P08LogP6) / ((1 : Rat) - (q11EdgeS005G035082P08LogY ^ 2))))) = N3.frac (-20004750704957559238710622872410131599166709603633654751123710433961586931007105555850391876349372748143855075863656903657601623919086990350135617184871698885021) (629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1065141250523 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-20004750704957559238710622872410131599166709603633654751123710433961586931007105555850391876349372748143855075863656903657601623919086990350135617184871698885021 : Int) * 1065141250523 + (1 : Int) * 629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720) * (629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720 : Int) = (-20004750704366183631318695423281458610363634625386570301956768817017073330349111928052671587364979445576001863130243239311494324586184697015075165300733580372381 : Int) * 629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720 * 1065141250523 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P08LogY) * q11EdgeS005G035082P08LogP6) / ((1 : Rat) - (q11EdgeS005G035082P08LogY ^ 2))))) + ((q11EdgeS005G035082P08LogUp - q11EdgeS005G035082P08LogDown) / q11EdgeS005G035082P08LogDown)) = N3.frac (-20004750704366183631318695423281458610363634625386570301956768817017073330349111928052671587364979445576001863130243239311494324586184697015075165300733580372381) (629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G035082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (60071807287810925077457829859661031657965712801405221887932859698184658846724434194317400353201778227841508623911715307100852241695485874144777971325468672000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-20004750704366183631318695423281458610363634625386570301956768817017073330349111928052671587364979445576001863130243239311494324586184697015075165300733580372381 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720) * (60071807287810925077457829859661031657965712801405221887932859698184658846724434194317400353201778227841508623911715307100852241695485874144777971325468672000000000000000000000 : Int) = (39730802157400130973525230644918430454081460020990666164425925369540976252923112949751822469588419942940613816126544173053883030386827429067099862970301547711566397877637974771 : Int) * 629898553986236285740204214029239259317830552664462819463610862908836768348629203097405623927589078070371377468268507898585832401880857959672347060605746382110720 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P08LogY) * q11EdgeS005G035082P08LogP6) / ((1 : Rat) - (q11EdgeS005G035082P08LogY ^ 2))))) + ((q11EdgeS005G035082P08LogUp - q11EdgeS005G035082P08LogDown) / q11EdgeS005G035082P08LogDown)) + ((q11EdgeS005G035082P08LogK : Rat) * L2.hi)) = N3.frac (39730802157400130973525230644918430454081460020990666164425925369540976252923112949751822469588419942940613816126544173053883030386827429067099862970301547711566397877637974771) (60071807287810925077457829859661031657965712801405221887932859698184658846724434194317400353201778227841508623911715307100852241695485874144777971325468672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (60071807287810925077457829859661031657965712801405221887932859698184658846724434194317400353201778227841508623911715307100852241695485874144777971325468672000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (727204339692 : Int) * 60071807287810925077457829859661031657965712801405221887932859698184658846724434194317400353201778227841508623911715307100852241695485874144777971325468672000000000000000000000 ≤ (39730802157343733000652296192611246067509022065264329451409685105733474037688736519964571202415720193113757117152669715863084001285267384185121196021754122130078518404847662349 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (39730802157343733000652296192611246067509022065264329451409685105733474037688736519964571202415720193113757117152669715863084001285267384185121196021754122130078518404847662349 : Int) * 1099511627776 < ((727204339692 : Int)+1) * 60071807287810925077457829859661031657965712801405221887932859698184658846724434194317400353201778227841508623911715307100852241695485874144777971325468672000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P08LogY) * q11EdgeS005G035082P08LogP6) / ((1 : Rat) - (q11EdgeS005G035082P08LogY ^ 2))))) + ((q11EdgeS005G035082P08LogK : Rat) * L2.lo))) = N3.frac (727204339692) 1099511627776 := root129_rdn_cert (727204339692 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (60071807287810925077457829859661031657965712801405221887932859698184658846724434194317400353201778227841508623911715307100852241695485874144777971325468672000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((727204339694 : Int)-1) * 60071807287810925077457829859661031657965712801405221887932859698184658846724434194317400353201778227841508623911715307100852241695485874144777971325468672000000000000000000000 < (39730802157400130973525230644918430454081460020990666164425925369540976252923112949751822469588419942940613816126544173053883030386827429067099862970301547711566397877637974771 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (39730802157400130973525230644918430454081460020990666164425925369540976252923112949751822469588419942940613816126544173053883030386827429067099862970301547711566397877637974771 : Int) * 1099511627776 ≤ (727204339694 : Int) * 60071807287810925077457829859661031657965712801405221887932859698184658846724434194317400353201778227841508623911715307100852241695485874144777971325468672000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P08LogY) * q11EdgeS005G035082P08LogP6) / ((1 : Rat) - (q11EdgeS005G035082P08LogY ^ 2))))) + ((q11EdgeS005G035082P08LogUp - q11EdgeS005G035082P08LogDown) / q11EdgeS005G035082P08LogDown)) + ((q11EdgeS005G035082P08LogK : Rat) * L2.hi))) = N3.frac (727204339694) 1099511627776 := root129_rup_cert (727204339694 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G035082P08LogPositive.lo = N3.frac (181801084923) (274877906944) := by simp only [q11EdgeS005G035082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G035082P08LogPositive.hi = N3.frac (363602169847) (549755813888) := by simp only [q11EdgeS005G035082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (727204339692 : Int) * 274877906944 = (181801084923 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P08LogY) * q11EdgeS005G035082P08LogP6) / ((1 : Rat) - (q11EdgeS005G035082P08LogY ^ 2))))) + ((q11EdgeS005G035082P08LogK : Rat) * L2.lo))) = q11EdgeS005G035082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (727204339694 : Int) * 549755813888 = (363602169847 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G035082P08LogY * q11EdgeS005G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P08LogY) * q11EdgeS005G035082P08LogP6) / ((1 : Rat) - (q11EdgeS005G035082P08LogY ^ 2))))) + ((q11EdgeS005G035082P08LogUp - q11EdgeS005G035082P08LogDown) / q11EdgeS005G035082P08LogDown)) + ((q11EdgeS005G035082P08LogK : Rat) * L2.hi))) = q11EdgeS005G035082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G035082P08LogValue : QI := ⟨((181801084923 : Rat) / 274877906944), ((363602169847 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082P08LogValue_exact : logI q11EdgeS005G035082P08LogArgument = q11EdgeS005G035082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082P08LogArgument q11EdgeS005G035082P08LogK q11EdgeS005G035082P08LogPositive q11EdgeS005G035082P08LogValue q11EdgeS005G035082P08LogK_exact q11EdgeS005G035082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P08LogArgument = N3.frac (128192022960550155998659278154957967341361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 66164285611861082016257581382184025000000 < (128192022960550155998659278154957967341361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P08LogPositive.lo = N3.frac (181801084923) (274877906944) := by simp only [q11EdgeS005G035082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082P08LogPositive.hi = N3.frac (363602169847) (549755813888) := by simp only [q11EdgeS005G035082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082P08LogValue.lo = N3.frac (181801084923) (274877906944) := by simp only [q11EdgeS005G035082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082P08LogValue.hi = N3.frac (363602169847) (549755813888) := by simp only [q11EdgeS005G035082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (181801084923 : Int) * 274877906944 = (181801084923 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P08LogPositive.lo = q11EdgeS005G035082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (363602169847 : Int) * 549755813888 = (363602169847 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082P08LogPositive.hi = q11EdgeS005G035082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082P08AtanMagnitude : Rat := ((352175940439676655481 : Rat) / 64530070013750000000)
def q11EdgeS005G035082P08AtanReduced : Rat := ((64530070013750000000 : Rat) / 352175940439676655481)
def q11EdgeS005G035082P08AtanRatio : Rat := ((-94055660384676655481 : Rat) / 1473233831772456621924)
def q11EdgeS005G035082P08AtanDown : Rat := ((-35098057763 : Rat) / 549755813888)
def q11EdgeS005G035082P08AtanUp : Rat := ((-70196115525 : Rat) / 1099511627776)
def q11EdgeS005G035082P08AtanIndex : Nat := 1
theorem q11EdgeS005G035082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082P08AtanArgument = q11EdgeS005G035082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082P08AtanArgument = N3.frac (-352175940439676655481) (64530070013750000000) := by simp only [q11EdgeS005G035082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-352175940439676655481 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G035082P08AtanArgument) = N3.frac (352175940439676655481) (64530070013750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-352175940439676655481) (64530070013750000000))
  have hBridge8 : q11EdgeS005G035082P08AtanMagnitude = N3.frac (352175940439676655481) (64530070013750000000) := by simp only [q11EdgeS005G035082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (352175940439676655481 : Int) * 64530070013750000000 = (352175940439676655481 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G035082P08AtanArgument) = q11EdgeS005G035082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G035082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082P08AtanMagnitude = q11EdgeS005G035082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G035082P08AtanMagnitude = N3.frac (352175940439676655481) (64530070013750000000) := by simp only [q11EdgeS005G035082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 64530070013750000000 < (352175940439676655481 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (352175940439676655481 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (352175940439676655481 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 64530070013750000000 * (352175940439676655481 : Int) = (64530070013750000000 : Int) * 1 * (352175940439676655481 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082P08AtanMagnitude) = N3.frac (64530070013750000000) (352175940439676655481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082P08AtanReduced = N3.frac (64530070013750000000) (352175940439676655481) := by simp only [q11EdgeS005G035082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (352175940439676655481 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (352175940439676655481 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (64530070013750000000 : Int) * 352175940439676655481 = (64530070013750000000 : Int) * 352175940439676655481 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082P08AtanMagnitude) = q11EdgeS005G035082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082P08AtanIndex_exact : atIdx q11EdgeS005G035082P08AtanReduced = q11EdgeS005G035082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G035082P08AtanReduced = N3.frac (64530070013750000000) (352175940439676655481) := by simp only [q11EdgeS005G035082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (352175940439676655481 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 352175940439676655481 ≤ (64530070013750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (352175940439676655481 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (64530070013750000000 : Int) * 8 < (3 : Int) * 352175940439676655481 := by decide +kernel
  have hBridge25 : q11EdgeS005G035082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G035082P08AtanIndex]
theorem q11EdgeS005G035082P08AtanRatio_exact : (q11EdgeS005G035082P08AtanReduced - (q11EdgeS005G035082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082P08AtanReduced * ((q11EdgeS005G035082P08AtanIndex : Rat) / 4)) = q11EdgeS005G035082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G035082P08AtanReduced = N3.frac (64530070013750000000) (352175940439676655481) := by simp only [q11EdgeS005G035082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G035082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G035082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G035082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (352175940439676655481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1408703761758706621924 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((64530070013750000000 : Int) * 4 - (1 : Int) * 352175940439676655481) * (1408703761758706621924 : Int) = (-94055660384676655481 : Int) * 352175940439676655481 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P08AtanReduced - ((q11EdgeS005G035082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-94055660384676655481) (1408703761758706621924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (352175940439676655481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (352175940439676655481 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64530070013750000000 : Int) * (1 : Int) * (352175940439676655481 : Int) = (16132517503437500000 : Int) * 352175940439676655481 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P08AtanReduced * ((q11EdgeS005G035082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (16132517503437500000) (352175940439676655481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (352175940439676655481 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (352175940439676655481 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 352175940439676655481 + (16132517503437500000 : Int) * 1) * (352175940439676655481 : Int) = (368308457943114155481 : Int) * 1 * 352175940439676655481 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082P08AtanReduced * ((q11EdgeS005G035082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (368308457943114155481) (352175940439676655481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1408703761758706621924 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (352175940439676655481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1473233831772456621924 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (368308457943114155481 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-94055660384676655481 : Int) * 352175940439676655481 * (1473233831772456621924 : Int) = (-94055660384676655481 : Int) * 1408703761758706621924 * (368308457943114155481 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082P08AtanReduced - ((q11EdgeS005G035082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P08AtanReduced * ((q11EdgeS005G035082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-94055660384676655481) (1473233831772456621924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082P08AtanRatio = N3.frac (-94055660384676655481) (1473233831772456621924) := by simp only [q11EdgeS005G035082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1473233831772456621924 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1473233831772456621924 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-94055660384676655481 : Int) * 1473233831772456621924 = (-94055660384676655481 : Int) * 1473233831772456621924 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082P08AtanReduced - ((q11EdgeS005G035082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P08AtanReduced * ((q11EdgeS005G035082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082P08AtanDown_exact : rdn q11EdgeS005G035082P08AtanRatio = q11EdgeS005G035082P08AtanDown := by
  have hBridge1 : q11EdgeS005G035082P08AtanRatio = N3.frac (-94055660384676655481) (1473233831772456621924) := by simp only [q11EdgeS005G035082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1473233831772456621924 : Nat) := by decide +kernel
  have hInt3 : (-70196115526 : Int) * 1473233831772456621924 ≤ (-94055660384676655481 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-94055660384676655481 : Int) * 1099511627776 < ((-70196115526 : Int)+1) * 1473233831772456621924 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082P08AtanRatio) = N3.frac (-70196115526) 1099511627776 := root129_rdn_cert (-70196115526 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-70196115526 : Int) * 549755813888 = (-35098057763 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082P08AtanRatio) = q11EdgeS005G035082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082P08AtanUp_exact : rup q11EdgeS005G035082P08AtanRatio = q11EdgeS005G035082P08AtanUp := by
  have hBridge1 : q11EdgeS005G035082P08AtanRatio = N3.frac (-94055660384676655481) (1473233831772456621924) := by simp only [q11EdgeS005G035082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1473233831772456621924 : Nat) := by decide +kernel
  have hInt3 : ((-70196115525 : Int)-1) * 1473233831772456621924 < (-94055660384676655481 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-94055660384676655481 : Int) * 1099511627776 ≤ (-70196115525 : Int) * 1473233831772456621924 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082P08AtanRatio) = N3.frac (-70196115525) 1099511627776 := root129_rup_cert (-70196115525 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P08AtanUp = N3.frac (-70196115525) (1099511627776) := by simp only [q11EdgeS005G035082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-70196115525 : Int) * 1099511627776 = (-70196115525 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082P08AtanRatio) = q11EdgeS005G035082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082P08AtanH0 : Rat := ((8725946309470484518098062682189816133777781542331989695089086223052971146625621752602048651442222763377250511097175995597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G035082P08AtanH1 : Rat := ((9613473393137852788042052504506836647596142305348483972157150153962074737317065061627266911552027 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G035082P08AtanH2 : Rat := ((19076117438515763370411737837989342319288237200249827417902370536490533437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G035082P08AtanH3 : Rat := ((9014469039739216113668520926683744394432480525935 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G035082P08AtanH4 : Rat := ((3313459141011616269364463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G035082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P08AtanP1 : Rat := ((1231873658734884564169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G035082P08AtanP2 : Rat := ((1517512711084870837081258843057861078660561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G035082P08AtanP3 : Rat := ((1869383935580813653839335294520654341543864429442952596774038809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G035082P08AtanP4 : Rat := ((2302844828304154669135243927429790171733691961708133399535840257605609627525856834721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G035082P08AtanP5 : Rat := ((2836813884141746066862546973004642286752776533416228099651371290340692967785997867185949405180231951711849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G035082P08AtanP6 : Rat := ((3494596298607611652769153441797008710249434525190069850690158727832358604026632664987409859450006458750114338301732405838138481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G035082P08AtanH6_exact : hsum (-q11EdgeS005G035082P08AtanDown ^ 2) 6 0 = q11EdgeS005G035082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge8 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (-1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082P08AtanH5_exact : hsum (-q11EdgeS005G035082P08AtanDown ^ 2) 5 1 = q11EdgeS005G035082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge8 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (-1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1231873658734884564169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH6)) = q11EdgeS005G035082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P08AtanDown ^ 2) 5 0 q11EdgeS005G035082P08AtanH6 q11EdgeS005G035082P08AtanH5 q11EdgeS005G035082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b7e7599da45a9a5f : q11EdgeS005G035082P08AtanH4 = N3.frac (3313459141011616269364463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanH4_exact : hsum (-q11EdgeS005G035082P08AtanDown ^ 2) 4 2 = q11EdgeS005G035082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge8 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (-1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P08AtanH4 = N3.frac (3313459141011616269364463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b7e7599da45a9a5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1231873658734884564169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1231873658734884564169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH5) = N3.frac (-1231873658734884564169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1231873658734884564169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313459141011616269364463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH5)) = N3.frac (3313459141011616269364463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313459141011616269364463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313459141011616269364463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH5)) = q11EdgeS005G035082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P08AtanDown ^ 2) 4 1 q11EdgeS005G035082P08AtanH5 q11EdgeS005G035082P08AtanH4 q11EdgeS005G035082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87ff36fc0323ae60 : q11EdgeS005G035082P08AtanH3 = N3.frac (9014469039739216113668520926683744394432480525935) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanH3_exact : hsum (-q11EdgeS005G035082P08AtanDown ^ 2) 3 3 = q11EdgeS005G035082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge8 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (-1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P08AtanH3 = N3.frac (9014469039739216113668520926683744394432480525935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_87ff36fc0323ae60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P08AtanH4 = N3.frac (3313459141011616269364463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b7e7599da45a9a5f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1231873658734884564169 : Int) * (3313459141011616269364463 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4081763035106527530968425106893827098371726247 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH4) = N3.frac (-4081763035106527530968425106893827098371726247) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4081763035106527530968425106893827098371726247 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9014469039739216113668520926683744394432480525935 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH4)) = N3.frac (9014469039739216113668520926683744394432480525935) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9014469039739216113668520926683744394432480525935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9014469039739216113668520926683744394432480525935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH4)) = q11EdgeS005G035082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P08AtanDown ^ 2) 3 2 q11EdgeS005G035082P08AtanH4 q11EdgeS005G035082P08AtanH3 q11EdgeS005G035082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_27daf087ebd9cf1d : q11EdgeS005G035082P08AtanH2 = N3.frac (19076117438515763370411737837989342319288237200249827417902370536490533437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanH2_exact : hsum (-q11EdgeS005G035082P08AtanDown ^ 2) 2 4 = q11EdgeS005G035082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge8 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (-1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P08AtanH2 = N3.frac (19076117438515763370411737837989342319288237200249827417902370536490533437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_27daf087ebd9cf1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P08AtanH3 = N3.frac (9014469039739216113668520926683744394432480525935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_87ff36fc0323ae60
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1231873658734884564169 : Int) * (9014469039739216113668520926683744394432480525935 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-11104686957535889671481082448514446981247374121296822601629322376223015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH3) = N3.frac (-11104686957535889671481082448514446981247374121296822601629322376223015) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-11104686957535889671481082448514446981247374121296822601629322376223015 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19076117438515763370411737837989342319288237200249827417902370536490533437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH3)) = N3.frac (19076117438515763370411737837989342319288237200249827417902370536490533437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19076117438515763370411737837989342319288237200249827417902370536490533437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19076117438515763370411737837989342319288237200249827417902370536490533437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH3)) = q11EdgeS005G035082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P08AtanDown ^ 2) 2 3 q11EdgeS005G035082P08AtanH3 q11EdgeS005G035082P08AtanH2 q11EdgeS005G035082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0e376313fad3419a : q11EdgeS005G035082P08AtanH1 = N3.frac (9613473393137852788042052504506836647596142305348483972157150153962074737317065061627266911552027) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanH1_exact : hsum (-q11EdgeS005G035082P08AtanDown ^ 2) 1 5 = q11EdgeS005G035082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge8 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (-1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P08AtanH1 = N3.frac (9613473393137852788042052504506836647596142305348483972157150153962074737317065061627266911552027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0e376313fad3419a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P08AtanH2 = N3.frac (19076117438515763370411737837989342319288237200249827417902370536490533437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_27daf087ebd9cf1d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1231873658734884564169 : Int) * (19076117438515763370411737837989342319288237200249827417902370536490533437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-23499366583440747763611833875322306959028488877820517252353975079580666107309294921644066618853 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH2) = N3.frac (-23499366583440747763611833875322306959028488877820517252353975079580666107309294921644066618853) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-23499366583440747763611833875322306959028488877820517252353975079580666107309294921644066618853 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9613473393137852788042052504506836647596142305348483972157150153962074737317065061627266911552027 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH2)) = N3.frac (9613473393137852788042052504506836647596142305348483972157150153962074737317065061627266911552027) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9613473393137852788042052504506836647596142305348483972157150153962074737317065061627266911552027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9613473393137852788042052504506836647596142305348483972157150153962074737317065061627266911552027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH2)) = q11EdgeS005G035082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P08AtanDown ^ 2) 1 4 q11EdgeS005G035082P08AtanH2 q11EdgeS005G035082P08AtanH1 q11EdgeS005G035082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fb2bd1a3bf153105 : q11EdgeS005G035082P08AtanH0 = N3.frac (8725946309470484518098062682189816133777781542331989695089086223052971146625621752602048651442222763377250511097175995597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanH0_exact : hsum (-q11EdgeS005G035082P08AtanDown ^ 2) 0 6 = q11EdgeS005G035082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge8 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (-1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P08AtanH0 = N3.frac (8725946309470484518098062682189816133777781542331989695089086223052971146625621752602048651442222763377250511097175995597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb2bd1a3bf153105
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P08AtanH1 = N3.frac (9613473393137852788042052504506836647596142305348483972157150153962074737317065061627266911552027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0e376313fad3419a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1231873658734884564169 : Int) * (9613473393137852788042052504506836647596142305348483972157150153962074737317065061627266911552027 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-11842584641955192016937250418031663636701438286427757995127322272560113421599672585179033241056129128027312033263520563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH1) = N3.frac (-11842584641955192016937250418031663636701438286427757995127322272560113421599672585179033241056129128027312033263520563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-11842584641955192016937250418031663636701438286427757995127322272560113421599672585179033241056129128027312033263520563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8725946309470484518098062682189816133777781542331989695089086223052971146625621752602048651442222763377250511097175995597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH1)) = N3.frac (8725946309470484518098062682189816133777781542331989695089086223052971146625621752602048651442222763377250511097175995597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8725946309470484518098062682189816133777781542331989695089086223052971146625621752602048651442222763377250511097175995597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8725946309470484518098062682189816133777781542331989695089086223052971146625621752602048651442222763377250511097175995597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P08AtanDown ^ 2)) * q11EdgeS005G035082P08AtanH1)) = q11EdgeS005G035082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P08AtanDown ^ 2) 0 5 q11EdgeS005G035082P08AtanH1 q11EdgeS005G035082P08AtanH0 q11EdgeS005G035082P08AtanH1_exact hBridge33
theorem q11EdgeS005G035082P08AtanP0_exact : (q11EdgeS005G035082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G035082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b45a6b7f9f768e68 : q11EdgeS005G035082P08AtanP1 = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanP1_exact : (q11EdgeS005G035082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G035082P08AtanP1 = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b45a6b7f9f768e68
  have hBridge2 : q11EdgeS005G035082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge10 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1231873658734884564169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P08AtanP0 * (q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1231873658734884564169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1231873658734884564169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P08AtanP0 * (q11EdgeS005G035082P08AtanDown ^ 2)) = q11EdgeS005G035082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P08AtanDown ^ 2) 0 q11EdgeS005G035082P08AtanP0 q11EdgeS005G035082P08AtanP1 q11EdgeS005G035082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_36ce4f28e1890f74 : q11EdgeS005G035082P08AtanP2 = N3.frac (1517512711084870837081258843057861078660561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanP2_exact : (q11EdgeS005G035082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G035082P08AtanP2 = N3.frac (1517512711084870837081258843057861078660561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_36ce4f28e1890f74
  have hBridge2 : q11EdgeS005G035082P08AtanP1 = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b45a6b7f9f768e68
  have hBridge3 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge10 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1231873658734884564169 : Int) * (1231873658734884564169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1517512711084870837081258843057861078660561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P08AtanP1 * (q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (1517512711084870837081258843057861078660561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1517512711084870837081258843057861078660561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1517512711084870837081258843057861078660561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P08AtanP1 * (q11EdgeS005G035082P08AtanDown ^ 2)) = q11EdgeS005G035082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P08AtanDown ^ 2) 1 q11EdgeS005G035082P08AtanP1 q11EdgeS005G035082P08AtanP2 q11EdgeS005G035082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5a826b7358818c3c : q11EdgeS005G035082P08AtanP3 = N3.frac (1869383935580813653839335294520654341543864429442952596774038809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanP3_exact : (q11EdgeS005G035082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G035082P08AtanP3 = N3.frac (1869383935580813653839335294520654341543864429442952596774038809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a826b7358818c3c
  have hBridge2 : q11EdgeS005G035082P08AtanP2 = N3.frac (1517512711084870837081258843057861078660561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_36ce4f28e1890f74
  have hBridge3 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge10 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1517512711084870837081258843057861078660561 : Int) * (1231873658734884564169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1869383935580813653839335294520654341543864429442952596774038809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P08AtanP2 * (q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (1869383935580813653839335294520654341543864429442952596774038809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1869383935580813653839335294520654341543864429442952596774038809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1869383935580813653839335294520654341543864429442952596774038809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P08AtanP2 * (q11EdgeS005G035082P08AtanDown ^ 2)) = q11EdgeS005G035082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P08AtanDown ^ 2) 2 q11EdgeS005G035082P08AtanP2 q11EdgeS005G035082P08AtanP3 q11EdgeS005G035082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_08c5be5746147991 : q11EdgeS005G035082P08AtanP4 = N3.frac (2302844828304154669135243927429790171733691961708133399535840257605609627525856834721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanP4_exact : (q11EdgeS005G035082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G035082P08AtanP4 = N3.frac (2302844828304154669135243927429790171733691961708133399535840257605609627525856834721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_08c5be5746147991
  have hBridge2 : q11EdgeS005G035082P08AtanP3 = N3.frac (1869383935580813653839335294520654341543864429442952596774038809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a826b7358818c3c
  have hBridge3 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge10 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1869383935580813653839335294520654341543864429442952596774038809 : Int) * (1231873658734884564169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2302844828304154669135243927429790171733691961708133399535840257605609627525856834721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P08AtanP3 * (q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (2302844828304154669135243927429790171733691961708133399535840257605609627525856834721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2302844828304154669135243927429790171733691961708133399535840257605609627525856834721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2302844828304154669135243927429790171733691961708133399535840257605609627525856834721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P08AtanP3 * (q11EdgeS005G035082P08AtanDown ^ 2)) = q11EdgeS005G035082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P08AtanDown ^ 2) 3 q11EdgeS005G035082P08AtanP3 q11EdgeS005G035082P08AtanP4 q11EdgeS005G035082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b4d16ad24bc5b191 : q11EdgeS005G035082P08AtanP5 = N3.frac (2836813884141746066862546973004642286752776533416228099651371290340692967785997867185949405180231951711849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanP5_exact : (q11EdgeS005G035082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G035082P08AtanP5 = N3.frac (2836813884141746066862546973004642286752776533416228099651371290340692967785997867185949405180231951711849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b4d16ad24bc5b191
  have hBridge2 : q11EdgeS005G035082P08AtanP4 = N3.frac (2302844828304154669135243927429790171733691961708133399535840257605609627525856834721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_08c5be5746147991
  have hBridge3 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge10 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2302844828304154669135243927429790171733691961708133399535840257605609627525856834721 : Int) * (1231873658734884564169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2836813884141746066862546973004642286752776533416228099651371290340692967785997867185949405180231951711849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P08AtanP4 * (q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (2836813884141746066862546973004642286752776533416228099651371290340692967785997867185949405180231951711849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2836813884141746066862546973004642286752776533416228099651371290340692967785997867185949405180231951711849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2836813884141746066862546973004642286752776533416228099651371290340692967785997867185949405180231951711849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P08AtanP4 * (q11EdgeS005G035082P08AtanDown ^ 2)) = q11EdgeS005G035082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P08AtanDown ^ 2) 4 q11EdgeS005G035082P08AtanP4 q11EdgeS005G035082P08AtanP5 q11EdgeS005G035082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c7daa9e9901b15a1 : q11EdgeS005G035082P08AtanP6 = N3.frac (3494596298607611652769153441797008710249434525190069850690158727832358604026632664987409859450006458750114338301732405838138481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanP6_exact : (q11EdgeS005G035082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G035082P08AtanP6 = N3.frac (3494596298607611652769153441797008710249434525190069850690158727832358604026632664987409859450006458750114338301732405838138481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c7daa9e9901b15a1
  have hBridge2 : q11EdgeS005G035082P08AtanP5 = N3.frac (2836813884141746066862546973004642286752776533416228099651371290340692967785997867185949405180231951711849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b4d16ad24bc5b191
  have hBridge3 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35098057763 : Int) * (-35098057763 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1231873658734884564169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P08AtanDown ^ 2) = (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanDown) := pow_two q11EdgeS005G035082P08AtanDown
  have hBridge10 : (q11EdgeS005G035082P08AtanDown ^ 2) = N3.frac (1231873658734884564169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2836813884141746066862546973004642286752776533416228099651371290340692967785997867185949405180231951711849 : Int) * (1231873658734884564169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3494596298607611652769153441797008710249434525190069850690158727832358604026632664987409859450006458750114338301732405838138481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P08AtanP5 * (q11EdgeS005G035082P08AtanDown ^ 2)) = N3.frac (3494596298607611652769153441797008710249434525190069850690158727832358604026632664987409859450006458750114338301732405838138481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3494596298607611652769153441797008710249434525190069850690158727832358604026632664987409859450006458750114338301732405838138481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3494596298607611652769153441797008710249434525190069850690158727832358604026632664987409859450006458750114338301732405838138481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P08AtanP5 * (q11EdgeS005G035082P08AtanDown ^ 2)) = q11EdgeS005G035082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P08AtanDown ^ 2) 5 q11EdgeS005G035082P08AtanP5 q11EdgeS005G035082P08AtanP6 q11EdgeS005G035082P08AtanP5_exact hBridge19
def q11EdgeS005G035082P08AtanSeries : QI := ⟨((-1203313072884363099986418189537376558734927329031995436701243171395866646653724543849382813328628708007348553071364888977539400915081925621228165780789730187 : Rat) / (45045 * 2 ^ 507)), ((-1203313072867196824771660914722442225213681818922137811802657757196541658308177262960879864715233871555668230931356676241334359474777612025589642205562987637 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G035082P08AtanShifted : QI := ⟨((326186414577830969642741227897411702879722687332138680358029800730101379778754429953453335590797687434609150772537775878273656796503146384505440469589882038624209138845797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((326186414579468073224408598128820856953260514572378684046303675612428603635372323645997402726542856995500097053500359710296670317321375593039941788848643528273249263974299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G035082P08AtanPositive : QI := ⟨((2501129622830260555922682298827404540621133139472045944602107252936474857568814889807201565498541048215275882682565691853452013210477952459585030376509626020491999726766181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2501129622831897659513349295519548662378676345734112071569897646432328073456821629915510424312694943687099257021927955419292268594487462393132360755894694122084837674481563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G035082P08AtanValue : QI := ⟨((-1527852914161 : Rat) / 1099511627776), ((-1527852914159 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fa3c2adb24009d01 : q11EdgeS005G035082P08AtanSeries.lo = N3.frac (-1203313072884363099986418189537376558734927329031995436701243171395866646653724543849382813328628708007348553071364888977539400915081925621228165780789730187) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7400418d8524995b : q11EdgeS005G035082P08AtanSeries.hi = N3.frac (-1203313072867196824771660914722442225213681818922137811802657757196541658308177262960879864715233871555668230931356676241334359474777612025589642205562987637) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanSeries_exact : atser q11EdgeS005G035082P08AtanRatio = q11EdgeS005G035082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082P08AtanRatio q11EdgeS005G035082P08AtanDown q11EdgeS005G035082P08AtanUp q11EdgeS005G035082P08AtanH0 q11EdgeS005G035082P08AtanP6 q11EdgeS005G035082P08AtanSeries
    q11EdgeS005G035082P08AtanDown_exact q11EdgeS005G035082P08AtanUp_exact q11EdgeS005G035082P08AtanH0_exact q11EdgeS005G035082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P08AtanDown = N3.frac (-35098057763) (549755813888) := by simp only [q11EdgeS005G035082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P08AtanUp = N3.frac (-70196115525) (1099511627776) := by simp only [q11EdgeS005G035082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P08AtanH0 = N3.frac (8725946309470484518098062682189816133777781542331989695089086223052971146625621752602048651442222763377250511097175995597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb2bd1a3bf153105
  have hBridge7 : q11EdgeS005G035082P08AtanP6 = N3.frac (3494596298607611652769153441797008710249434525190069850690158727832358604026632664987409859450006458750114338301732405838138481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c7daa9e9901b15a1
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-35098057763 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-35098057763 : Int) * (8725946309470484518098062682189816133777781542331989695089086223052971146625621752602048651442222763377250511097175995597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-306263767606631739559803022917892877993681911978763404040957505687600683513038414808615999120455387806128219398609955599640539669511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanH0) = N3.frac (-306263767606631739559803022917892877993681911978763404040957505687600683513038414808615999120455387806128219398609955599640539669511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G035082P08AtanDown) = N3.frac (35098057763) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-35098057763) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (35098057763 : Int) * (3494596298607611652769153441797008710249434525190069850690158727832358604026632664987409859450006458750114338301732405838138481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (122653542746895950260363646404801670232948783103207550173527976445098718064656797666110738914732038099934589828568727303075942834531078003 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G035082P08AtanDown) * q11EdgeS005G035082P08AtanP6) = N3.frac (122653542746895950260363646404801670232948783103207550173527976445098718064656797666110738914732038099934589828568727303075942834531078003) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (122653542746895950260363646404801670232948783103207550173527976445098718064656797666110738914732038099934589828568727303075942834531078003 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (122653542746895950260363646404801670232948783103207550173527976445098718064656797666110738914732038099934589828568727303075942834531078003 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G035082P08AtanDown) * q11EdgeS005G035082P08AtanP6) / (13 : Rat)) = N3.frac (122653542746895950260363646404801670232948783103207550173527976445098718064656797666110738914732038099934589828568727303075942834531078003) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-306263767606631739559803022917892877993681911978763404040957505687600683513038414808615999120455387806128219398609955599640539669511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (122653542746895950260363646404801670232948783103207550173527976445098718064656797666110738914732038099934589828568727303075942834531078003 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1203313072884363099986418189537376558734927329031995436701243171395866646653724543849382813328628708007348553071364888977539400915081925621228165780789730187 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanH0) - (((-q11EdgeS005G035082P08AtanDown) * q11EdgeS005G035082P08AtanP6) / (13 : Rat))) = N3.frac (-1203313072884363099986418189537376558734927329031995436701243171395866646653724543849382813328628708007348553071364888977539400915081925621228165780789730187) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-306263767606631739559803022917892877993681911978763404040957505687600683513038414808615999120455387806128219398609955599640539669511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (122653542746895950260363646404801670232948783103207550173527976445098718064656797666110738914732038099934589828568727303075942834531078003 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1203313072884362249997366953548441254414857743756420722366176266167543944104847779315266625257020881859927873978340856430831888933801715304944322480419169397 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanH0) + (((-q11EdgeS005G035082P08AtanDown) * q11EdgeS005G035082P08AtanP6) / (13 : Rat))) = N3.frac (-1203313072884362249997366953548441254414857743756420722366176266167543944104847779315266625257020881859927873978340856430831888933801715304944322480419169397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-70196115525 : Int) * 549755813888 - (-35098057763 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G035082P08AtanUp - q11EdgeS005G035082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1203313072884362249997366953548441254414857743756420722366176266167543944104847779315266625257020881859927873978340856430831888933801715304944322480419169397 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1203313072867196824771660914722442225213681818922137811802657757196541658308177262960879864715233871555668230931356676241334359474777612025589642205562987637 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanH0) + (((-q11EdgeS005G035082P08AtanDown) * q11EdgeS005G035082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P08AtanUp - q11EdgeS005G035082P08AtanDown)) = N3.frac (-1203313072867196824771660914722442225213681818922137811802657757196541658308177262960879864715233871555668230931356676241334359474777612025589642205562987637) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G035082P08AtanSeries.lo = N3.frac (-1203313072884363099986418189537376558734927329031995436701243171395866646653724543849382813328628708007348553071364888977539400915081925621228165780789730187) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa3c2adb24009d01
  have hBridge53 : q11EdgeS005G035082P08AtanSeries.hi = N3.frac (-1203313072867196824771660914722442225213681818922137811802657757196541658308177262960879864715233871555668230931356676241334359474777612025589642205562987637) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7400418d8524995b
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1203313072884363099986418189537376558734927329031995436701243171395866646653724543849382813328628708007348553071364888977539400915081925621228165780789730187 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1203313072884363099986418189537376558734927329031995436701243171395866646653724543849382813328628708007348553071364888977539400915081925621228165780789730187 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanH0) - (((-q11EdgeS005G035082P08AtanDown) * q11EdgeS005G035082P08AtanP6) / (13 : Rat))) = q11EdgeS005G035082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1203313072867196824771660914722442225213681818922137811802657757196541658308177262960879864715233871555668230931356676241334359474777612025589642205562987637 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1203313072867196824771660914722442225213681818922137811802657757196541658308177262960879864715233871555668230931356676241334359474777612025589642205562987637 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G035082P08AtanDown * q11EdgeS005G035082P08AtanH0) + (((-q11EdgeS005G035082P08AtanDown) * q11EdgeS005G035082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P08AtanUp - q11EdgeS005G035082P08AtanDown)) = q11EdgeS005G035082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_12d83a8f83a23143 : q11EdgeS005G035082P08AtanShifted.lo = N3.frac (326186414577830969642741227897411702879722687332138680358029800730101379778754429953453335590797687434609150772537775878273656796503146384505440469589882038624209138845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f0a7b23b824bb89 : q11EdgeS005G035082P08AtanShifted.hi = N3.frac (326186414579468073224408598128820856953260514572378684046303675612428603635372323645997402726542856995500097053500359710296670317321375593039941788848643528273249263974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanShifted_exact : atanS q11EdgeS005G035082P08AtanReduced = q11EdgeS005G035082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082P08AtanReduced q11EdgeS005G035082P08AtanRatio q11EdgeS005G035082P08AtanIndex q11EdgeS005G035082P08AtanSeries q11EdgeS005G035082P08AtanShifted
    q11EdgeS005G035082P08AtanIndex_exact q11EdgeS005G035082P08AtanRatio_exact q11EdgeS005G035082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P08AtanSeries.lo = N3.frac (-1203313072884363099986418189537376558734927329031995436701243171395866646653724543849382813328628708007348553071364888977539400915081925621228165780789730187) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa3c2adb24009d01
  have hBridge9 : q11EdgeS005G035082P08AtanSeries.hi = N3.frac (-1203313072867196824771660914722442225213681818922137811802657757196541658308177262960879864715233871555668230931356676241334359474777612025589642205562987637) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7400418d8524995b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1203313072884363099986418189537376558734927329031995436701243171395866646653724543849382813328628708007348553071364888977539400915081925621228165780789730187 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (326186414577830969642741227897411702879722687332138680358029800730101379778754429953453335590797687434609150772537775878273656796503146384505440469589882038624209138845797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G035082P08AtanSeries.lo) = N3.frac (326186414577830969642741227897411702879722687332138680358029800730101379778754429953453335590797687434609150772537775878273656796503146384505440469589882038624209138845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1203313072867196824771660914722442225213681818922137811802657757196541658308177262960879864715233871555668230931356676241334359474777612025589642205562987637 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (326186414579468073224408598128820856953260514572378684046303675612428603635372323645997402726542856995500097053500359710296670317321375593039941788848643528273249263974299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G035082P08AtanSeries.hi) = N3.frac (326186414579468073224408598128820856953260514572378684046303675612428603635372323645997402726542856995500097053500359710296670317321375593039941788848643528273249263974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G035082P08AtanShifted.lo = N3.frac (326186414577830969642741227897411702879722687332138680358029800730101379778754429953453335590797687434609150772537775878273656796503146384505440469589882038624209138845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12d83a8f83a23143
  have hBridge21 : q11EdgeS005G035082P08AtanShifted.hi = N3.frac (326186414579468073224408598128820856953260514572378684046303675612428603635372323645997402726542856995500097053500359710296670317321375593039941788848643528273249263974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f0a7b23b824bb89
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (326186414577830969642741227897411702879722687332138680358029800730101379778754429953453335590797687434609150772537775878273656796503146384505440469589882038624209138845797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (326186414577830969642741227897411702879722687332138680358029800730101379778754429953453335590797687434609150772537775878273656796503146384505440469589882038624209138845797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G035082P08AtanSeries.lo) = q11EdgeS005G035082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (326186414579468073224408598128820856953260514572378684046303675612428603635372323645997402726542856995500097053500359710296670317321375593039941788848643528273249263974299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (326186414579468073224408598128820856953260514572378684046303675612428603635372323645997402726542856995500097053500359710296670317321375593039941788848643528273249263974299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G035082P08AtanSeries.hi) = q11EdgeS005G035082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G035082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_15789f455c253f78 : q11EdgeS005G035082P08AtanPositive.lo = N3.frac (2501129622830260555922682298827404540621133139472045944602107252936474857568814889807201565498541048215275882682565691853452013210477952459585030376509626020491999726766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2bef0cd0ace10b1 : q11EdgeS005G035082P08AtanPositive.hi = N3.frac (2501129622831897659513349295519548662378676345734112071569897646432328073456821629915510424312694943687099257021927955419292268594487462393132360755894694122084837674481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P08AtanPositive_exact : atanP q11EdgeS005G035082P08AtanMagnitude = q11EdgeS005G035082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082P08AtanMagnitude q11EdgeS005G035082P08AtanReduced q11EdgeS005G035082P08AtanShifted q11EdgeS005G035082P08AtanPositive
    q11EdgeS005G035082P08AtanReduced_exact q11EdgeS005G035082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P08AtanMagnitude = N3.frac (352175940439676655481) (64530070013750000000) := by simp only [q11EdgeS005G035082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 64530070013750000000 < (352175940439676655481 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082P08AtanShifted.lo = N3.frac (326186414577830969642741227897411702879722687332138680358029800730101379778754429953453335590797687434609150772537775878273656796503146384505440469589882038624209138845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12d83a8f83a23143
  have hBridge24 : q11EdgeS005G035082P08AtanShifted.hi = N3.frac (326186414579468073224408598128820856953260514572378684046303675612428603635372323645997402726542856995500097053500359710296670317321375593039941788848643528273249263974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f0a7b23b824bb89
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (326186414579468073224408598128820856953260514572378684046303675612428603635372323645997402726542856995500097053500359710296670317321375593039941788848643528273249263974299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2501129622830260555922682298827404540621133139472045944602107252936474857568814889807201565498541048215275882682565691853452013210477952459585030376509626020491999726766181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P08AtanShifted.hi) = N3.frac (2501129622830260555922682298827404540621133139472045944602107252936474857568814889807201565498541048215275882682565691853452013210477952459585030376509626020491999726766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (326186414577830969642741227897411702879722687332138680358029800730101379778754429953453335590797687434609150772537775878273656796503146384505440469589882038624209138845797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2501129622831897659513349295519548662378676345734112071569897646432328073456821629915510424312694943687099257021927955419292268594487462393132360755894694122084837674481563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P08AtanShifted.lo) = N3.frac (2501129622831897659513349295519548662378676345734112071569897646432328073456821629915510424312694943687099257021927955419292268594487462393132360755894694122084837674481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082P08AtanPositive.lo = N3.frac (2501129622830260555922682298827404540621133139472045944602107252936474857568814889807201565498541048215275882682565691853452013210477952459585030376509626020491999726766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15789f455c253f78
  have hBridge46 : q11EdgeS005G035082P08AtanPositive.hi = N3.frac (2501129622831897659513349295519548662378676345734112071569897646432328073456821629915510424312694943687099257021927955419292268594487462393132360755894694122084837674481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2bef0cd0ace10b1
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2501129622830260555922682298827404540621133139472045944602107252936474857568814889807201565498541048215275882682565691853452013210477952459585030376509626020491999726766181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2501129622830260555922682298827404540621133139472045944602107252936474857568814889807201565498541048215275882682565691853452013210477952459585030376509626020491999726766181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P08AtanShifted.hi) = q11EdgeS005G035082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2501129622831897659513349295519548662378676345734112071569897646432328073456821629915510424312694943687099257021927955419292268594487462393132360755894694122084837674481563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2501129622831897659513349295519548662378676345734112071569897646432328073456821629915510424312694943687099257021927955419292268594487462393132360755894694122084837674481563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P08AtanShifted.lo) = q11EdgeS005G035082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082P08AtanValue_exact : atanI q11EdgeS005G035082P08AtanArgument = q11EdgeS005G035082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082P08AtanArgument q11EdgeS005G035082P08AtanMagnitude q11EdgeS005G035082P08AtanPositive q11EdgeS005G035082P08AtanValue
    q11EdgeS005G035082P08AtanMagnitude_exact q11EdgeS005G035082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P08AtanArgument = N3.frac (-352175940439676655481) (64530070013750000000) := by simp only [q11EdgeS005G035082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-352175940439676655481 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G035082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P08AtanPositive.lo = N3.frac (2501129622830260555922682298827404540621133139472045944602107252936474857568814889807201565498541048215275882682565691853452013210477952459585030376509626020491999726766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15789f455c253f78
  have hBridge10 : q11EdgeS005G035082P08AtanPositive.hi = N3.frac (2501129622831897659513349295519548662378676345734112071569897646432328073456821629915510424312694943687099257021927955419292268594487462393132360755894694122084837674481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2bef0cd0ace10b1
  have hBridge11 : (-q11EdgeS005G035082P08AtanPositive.hi) = N3.frac (-2501129622831897659513349295519548662378676345734112071569897646432328073456821629915510424312694943687099257021927955419292268594487462393132360755894694122084837674481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2501129622831897659513349295519548662378676345734112071569897646432328073456821629915510424312694943687099257021927955419292268594487462393132360755894694122084837674481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1527852914161 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-2501129622831897659513349295519548662378676345734112071569897646432328073456821629915510424312694943687099257021927955419292268594487462393132360755894694122084837674481563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 200633149788569540913801888489183552236329833353063105138996403798795694155583570339091521625992952972502626470349888768135322930267979698778199546416857762046248969306112 rfl
  have hInt14 : (-2501129622831897659513349295519548662378676345734112071569897646432328073456821629915510424312694943687099257021927955419292268594487462393132360755894694122084837674481563 : Int) * 1099511627776 < ((-1527852914161 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1599292142358423995887273915876041103666973889352135301138772879354162641526161611847394090053942993790945746167906256234430489094993342689981364970959142237953751030693887 rfl
  have hBridge15 : (rdn (-q11EdgeS005G035082P08AtanPositive.hi)) = N3.frac (-1527852914161) 1099511627776 := root129_rdn_cert (-1527852914161 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G035082P08AtanPositive.lo) = N3.frac (-2501129622830260555922682298827404540621133139472045944602107252936474857568814889807201565498541048215275882682565691853452013210477952459585030376509626020491999726766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2501129622830260555922682298827404540621133139472045944602107252936474857568814889807201565498541048215275882682565691853452013210477952459585030376509626020491999726766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1527852914159 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-2501129622830260555922682298827404540621133139472045944602107252936474857568814889807201565498541048215275882682565691853452013210477952459585030376509626020491999726766181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 200722291453779938653316949350227620187469813954971373462359627632473491019898285463920588341930868846245296857051090225413739403673472686950497319996248037969092142956543 rfl
  have hInt19 : (-2501129622830260555922682298827404540621133139472045944602107252936474857568814889807201565498541048215275882682565691853452013210477952459585030376509626020491999726766181 : Int) * 1099511627776 ≤ (-1527852914159 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1599203000693213598147758855014997035715833908750227032815409655520484844661846896722565023338005077917203075781205054777152072621587849701809067197379751962030907857043456 rfl
  have hBridge20 : (rup (-q11EdgeS005G035082P08AtanPositive.lo)) = N3.frac (-1527852914159) 1099511627776 := root129_rup_cert (-1527852914159 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P08AtanValue.lo = N3.frac (-1527852914161) (1099511627776) := by simp only [q11EdgeS005G035082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G035082P08AtanValue.hi = N3.frac (-1527852914159) (1099511627776) := by simp only [q11EdgeS005G035082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1527852914161 : Int) * 1099511627776 = (-1527852914161 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G035082P08AtanPositive.hi)) = q11EdgeS005G035082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1527852914159 : Int) * 1099511627776 = (-1527852914159 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G035082P08AtanPositive.lo)) = q11EdgeS005G035082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G035082P08 : EV := ⟨⟨((312134616599 : Rat) / 549755813888), ((624269233201 : Rat) / 1099511627776)⟩, ⟨((181801084923 : Rat) / 549755813888), ((363602169847 : Rat) / 1099511627776)⟩, ⟨((-1527852914161 : Rat) / 1099511627776), ((-1527852914159 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G035082P08AtU_exact : edge q11EdgeS005G035082P08U q11EdgeS005G035082Y = q11EdgeS005G035082P08 := by
  refine q11Edge082_exact q11EdgeS005G035082P08U q11EdgeS005G035082Y q11EdgeS005G035082P08LogArgument q11EdgeS005G035082P08AtanArgument q11EdgeS005G035082P08LogValue q11EdgeS005G035082P08AtanValue q11EdgeS005G035082P08
    q11EdgeS005G035082P08LogArgument_exact q11EdgeS005G035082P08AtanArgument_exact q11EdgeS005G035082P08LogValue_exact q11EdgeS005G035082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P08U = N3.frac (-352175940439676655481) (257224193286442405000) := by simp only [q11EdgeS005G035082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-352175940439676655481 : Int) * 1 < (0 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G035082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082P08LogValue.lo = N3.frac (181801084923) (274877906944) := by simp only [q11EdgeS005G035082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082P08LogValue.hi = N3.frac (363602169847) (549755813888) := by simp only [q11EdgeS005G035082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (181801084923 : Int) * (549755813888 : Int) = (181801084923 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.lo) = N3.frac (181801084923) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (363602169847 : Int) * (1099511627776 : Int) = (363602169847 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.hi) = N3.frac (363602169847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082P08AtanValue.lo = N3.frac (-1527852914161) (1099511627776) := by simp only [q11EdgeS005G035082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082P08AtanValue.hi = N3.frac (-1527852914159) (1099511627776) := by simp only [q11EdgeS005G035082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((363602169847 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-735909457929 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.hi) - (1 : Rat)) = N3.frac (-735909457929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-352175940439676655481 : Int) * (-735909457929 : Int) * (282820991463744739753622241280000 : Int) = (259169605424598237459058396758849 : Int) * 257224193286442405000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.hi) - (1 : Rat))) = N3.frac (259169605424598237459058396758849) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (-1527852914161 : Int) * (3535262393296809246920278016 : Int) = (-1232405694019016235496421875 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082P08AtanValue.lo) = N3.frac (-1232405694019016235496421875) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((259169605424598237459058396758849 : Int) * 3535262393296809246920278016 + (-1232405694019016235496421875 : Int) * 282820991463744739753622241280000) * (282820991463744739753622241280000 : Int) = (160577149903076938619344646758849 : Int) * 282820991463744739753622241280000 * 3535262393296809246920278016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P08AtanValue.lo)) = N3.frac (160577149903076938619344646758849) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((181801084923 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-367954728965 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.lo) - (1 : Rat)) = N3.frac (-367954728965) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (28282099146374473975362224128000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-352175940439676655481 : Int) * (-367954728965 : Int) * (28282099146374473975362224128000 : Int) = (25916960542495041339949807341433 : Int) * 257224193286442405000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.lo) - (1 : Rat))) = N3.frac (25916960542495041339949807341433) (28282099146374473975362224128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (-1527852914159 : Int) * (3535262393296809246920278016 : Int) = (-1232405694017402983746078125 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082P08AtanValue.hi) = N3.frac (-1232405694017402983746078125) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (28282099146374473975362224128000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (28282099146374473975362224128000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((25916960542495041339949807341433 : Int) * 3535262393296809246920278016 + (-1232405694017402983746078125 : Int) * 28282099146374473975362224128000) * (28282099146374473975362224128000 : Int) = (16057714990355817469981182341433 : Int) * 28282099146374473975362224128000 * 3535262393296809246920278016 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P08AtanValue.hi)) = N3.frac (16057714990355817469981182341433) (28282099146374473975362224128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (282820991463744739753622241280000 : Nat) := by decide +kernel
  have hInt79 : (624269233198 : Int) * 282820991463744739753622241280000 ≤ (160577149903076938619344646758849 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (160577149903076938619344646758849 : Int) * 1099511627776 < ((624269233198 : Int)+1) * 282820991463744739753622241280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P08AtanValue.lo))) = N3.frac (624269233198) 1099511627776 := root129_rdn_cert (624269233198 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (28282099146374473975362224128000 : Nat) := by decide +kernel
  have hInt83 : ((624269233201 : Int)-1) * 28282099146374473975362224128000 < (16057714990355817469981182341433 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (16057714990355817469981182341433 : Int) * 1099511627776 ≤ (624269233201 : Int) * 28282099146374473975362224128000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P08AtanValue.hi))) = N3.frac (624269233201) 1099511627776 := root129_rup_cert (624269233201 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082P08.g.lo = N3.frac (312134616599) (549755813888) := by simp only [q11EdgeS005G035082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (624269233198 : Int) * 549755813888 = (312134616599 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P08AtanValue.lo))) = q11EdgeS005G035082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082P08.g.hi = N3.frac (624269233201) (1099511627776) := by simp only [q11EdgeS005G035082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (624269233201 : Int) * 1099511627776 = (624269233201 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P08AtanValue.hi))) = q11EdgeS005G035082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082P08.l.lo = N3.frac (181801084923) (549755813888) := by simp only [q11EdgeS005G035082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (181801084923 : Int) * 549755813888 = (181801084923 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.lo) = q11EdgeS005G035082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082P08.l.hi = N3.frac (363602169847) (1099511627776) := by simp only [q11EdgeS005G035082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (363602169847 : Int) * 1099511627776 = (363602169847 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P08LogValue.hi) = q11EdgeS005G035082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082P08.a.lo = N3.frac (-1527852914161) (1099511627776) := by simp only [q11EdgeS005G035082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1527852914161 : Int) * 1099511627776 = (-1527852914161 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082P08AtanValue.lo = q11EdgeS005G035082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082P08.a.hi = N3.frac (-1527852914159) (1099511627776) := by simp only [q11EdgeS005G035082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1527852914159 : Int) * 1099511627776 = (-1527852914159 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082P08AtanValue.hi = q11EdgeS005G035082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082P08_exact : edge (q11EdgeS005G035082X - pinnedEdge 8) q11EdgeS005G035082Y = q11EdgeS005G035082P08 := by
  rw [q11EdgeS005G035082P08U_exact]
  exact q11EdgeS005G035082P08AtU_exact

end Li2Lean.P0.Q11Data
end
