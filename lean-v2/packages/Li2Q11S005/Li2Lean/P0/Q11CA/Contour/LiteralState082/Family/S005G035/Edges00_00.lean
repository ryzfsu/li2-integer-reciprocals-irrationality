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

def q11EdgeS005G035082P00U : Rat := ((-94951747153234250481 : Rat) / 257224193286442405000)
def q11EdgeS005G035082P00LogArgument : Rat := ((13179964223431205515482878634473848731361 : Rat) / 66164285611861082016257581382184025000000)
def q11EdgeS005G035082P00AtanArgument : Rat := ((-94951747153234250481 : Rat) / 64530070013750000000)
theorem q11EdgeS005G035082P00U_exact : q11EdgeS005G035082X - pinnedEdge 0 = q11EdgeS005G035082P00U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 32 - (8 : Int) * 257224193286442405000) * (257224193286442405000 : Int) = (-94951747153234250481 : Int) * 257224193286442405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X - pinnedEdge 0) = N3.frac (-94951747153234250481) (257224193286442405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082P00U = N3.frac (-94951747153234250481) (257224193286442405000) := by simp only [q11EdgeS005G035082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-94951747153234250481 : Int) * 257224193286442405000 = (-94951747153234250481 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X - pinnedEdge 0) = q11EdgeS005G035082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082P00LogArgument_exact : q11EdgeS005G035082P00U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082P00LogArgument := by
  have hBridge1 : q11EdgeS005G035082P00U = N3.frac (-94951747153234250481) (257224193286442405000) := by simp only [q11EdgeS005G035082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94951747153234250481 : Int) * (-94951747153234250481 : Int) * (66164285611861082016257581382184025000000 : Int) = (9015834287451728590293816134473848731361 : Int) * 257224193286442405000 * 257224193286442405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P00U * q11EdgeS005G035082P00U) = N3.frac (9015834287451728590293816134473848731361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00U ^ 2) = (q11EdgeS005G035082P00U * q11EdgeS005G035082P00U) := pow_two q11EdgeS005G035082P00U
  have hBridge8 : (q11EdgeS005G035082P00U ^ 2) = N3.frac (9015834287451728590293816134473848731361) (66164285611861082016257581382184025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9015834287451728590293816134473848731361 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 66164285611861082016257581382184025000000) * (66164285611861082016257581382184025000000 : Int) = (13179964223431205515482878634473848731361 : Int) * 66164285611861082016257581382184025000000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082P00U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (13179964223431205515482878634473848731361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082P00LogArgument = N3.frac (13179964223431205515482878634473848731361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13179964223431205515482878634473848731361 : Int) * 66164285611861082016257581382184025000000 = (13179964223431205515482878634473848731361 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082P00U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082P00AtanArgument_exact : q11EdgeS005G035082P00U / q11EdgeS005G035082Y = q11EdgeS005G035082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G035082P00U = N3.frac (-94951747153234250481) (257224193286442405000) := by simp only [q11EdgeS005G035082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94951747153234250481 : Int) * 51444838657288481 * (64530070013750000000 : Int) = (-94951747153234250481 : Int) * 257224193286442405000 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P00U / q11EdgeS005G035082Y) = N3.frac (-94951747153234250481) (64530070013750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082P00AtanArgument = N3.frac (-94951747153234250481) (64530070013750000000) := by simp only [q11EdgeS005G035082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-94951747153234250481 : Int) * 64530070013750000000 = (-94951747153234250481 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P00U / q11EdgeS005G035082Y) = q11EdgeS005G035082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082P00LogK : Int := -2
def q11EdgeS005G035082P00LogDown : Rat := ((219023356533 : Rat) / 274877906944)
def q11EdgeS005G035082P00LogUp : Rat := ((876093426133 : Rat) / 1099511627776)
def q11EdgeS005G035082P00LogY : Rat := ((-55854550411 : Rat) / 493901263477)
theorem q11EdgeS005G035082P00LogK_exact : logRed q11EdgeS005G035082P00LogArgument = q11EdgeS005G035082P00LogK := by
  have hBridge1 : q11EdgeS005G035082P00LogArgument = N3.frac (13179964223431205515482878634473848731361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66164285611861082016257581382184025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-7493071589809969618125279677228167177759 : Int) * 13179964223431205515482878634473848731361 + (1492624224141854051712800614293238505357 : Int) * 66164285611861082016257581382184025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082P00LogArgument.num = (13179964223431205515482878634473848731361 : Int) ∧ q11EdgeS005G035082P00LogArgument.den = (66164285611861082016257581382184025000000 : Nat) := N3.canonical hInt2 (-7493071589809969618125279677228167177759) (1492624224141854051712800614293238505357) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 13179964223431205515482878634473848731361 := by decide +kernel
  have hInt6 : (13179964223431205515482878634473848731361 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 13179964223431205515482878634473848731361 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 66164285611861082016257581382184025000000 := by decide +kernel
  have hInt9 : (66164285611861082016257581382184025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 66164285611861082016257581382184025000000 = 135 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13179964223431205515482878634473848731361 : Int) * 4 * (16541071402965270504064395345546006250000 : Int) = (13179964223431205515482878634473848731361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082P00LogArgument / pow2z (-2 : Int)) = N3.frac (13179964223431205515482878634473848731361) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (16541071402965270504064395345546006250000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (13179964223431205515482878634473848731361 : Int) * 3 ≤ (4 : Int) * 16541071402965270504064395345546006250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082P00LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (16541071402965270504064395345546006250000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 16541071402965270504064395345546006250000 ≤ (13179964223431205515482878634473848731361 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082P00LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (133 : Int) - 135 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082P00LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13179964223431205515482878634473848731361 : Int) - (Nat.log2 66164285611861082016257581382184025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G035082P00LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G035082P00LogDown_exact : rdn (q11EdgeS005G035082P00LogArgument / pow2z q11EdgeS005G035082P00LogK) = q11EdgeS005G035082P00LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G035082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G035082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G035082P00LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G035082P00LogArgument = N3.frac (13179964223431205515482878634473848731361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (13179964223431205515482878634473848731361 : Int) * 4 * (16541071402965270504064395345546006250000 : Int) = (13179964223431205515482878634473848731361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P00LogArgument / pow2z q11EdgeS005G035082P00LogK) = N3.frac (13179964223431205515482878634473848731361) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (16541071402965270504064395345546006250000 : Nat) := by decide +kernel
  have hInt18 : (876093426132 : Int) * 16541071402965270504064395345546006250000 ≤ (13179964223431205515482878634473848731361 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (13179964223431205515482878634473848731361 : Int) * 1099511627776 < ((876093426132 : Int)+1) * 16541071402965270504064395345546006250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G035082P00LogArgument / pow2z q11EdgeS005G035082P00LogK)) = N3.frac (876093426132) 1099511627776 := root129_rdn_cert (876093426132 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P00LogDown = N3.frac (219023356533) (274877906944) := by simp only [q11EdgeS005G035082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (876093426132 : Int) * 274877906944 = (219023356533 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G035082P00LogArgument / pow2z q11EdgeS005G035082P00LogK)) = q11EdgeS005G035082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G035082P00LogUp_exact : rup (q11EdgeS005G035082P00LogArgument / pow2z q11EdgeS005G035082P00LogK) = q11EdgeS005G035082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G035082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G035082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G035082P00LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G035082P00LogArgument = N3.frac (13179964223431205515482878634473848731361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13179964223431205515482878634473848731361 : Int) * 4 * (16541071402965270504064395345546006250000 : Int) = (13179964223431205515482878634473848731361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082P00LogArgument / pow2z q11EdgeS005G035082P00LogK) = N3.frac (13179964223431205515482878634473848731361) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (16541071402965270504064395345546006250000 : Nat) := by decide +kernel
  have hInt25 : ((876093426133 : Int)-1) * 16541071402965270504064395345546006250000 < (13179964223431205515482878634473848731361 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (13179964223431205515482878634473848731361 : Int) * 1099511627776 ≤ (876093426133 : Int) * 16541071402965270504064395345546006250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G035082P00LogArgument / pow2z q11EdgeS005G035082P00LogK)) = N3.frac (876093426133) 1099511627776 := root129_rup_cert (876093426133 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G035082P00LogUp = N3.frac (876093426133) (1099511627776) := by simp only [q11EdgeS005G035082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (876093426133 : Int) * 1099511627776 = (876093426133 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G035082P00LogArgument / pow2z q11EdgeS005G035082P00LogK)) = q11EdgeS005G035082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G035082P00LogY_exact : logCoordinate q11EdgeS005G035082P00LogDown = q11EdgeS005G035082P00LogY := by
  have hBridge1 : q11EdgeS005G035082P00LogDown = N3.frac (219023356533) (274877906944) := by simp only [q11EdgeS005G035082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((219023356533 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-55854550411 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082P00LogDown - (1 : Rat)) = N3.frac (-55854550411) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((219023356533 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (493901263477 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P00LogDown + (1 : Rat)) = N3.frac (493901263477) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-55854550411 : Int) * 274877906944 * (493901263477 : Int) = (-55854550411 : Int) * 274877906944 * (493901263477 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082P00LogDown - (1 : Rat)) / (q11EdgeS005G035082P00LogDown + (1 : Rat))) = N3.frac (-55854550411) (493901263477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082P00LogDown = ((q11EdgeS005G035082P00LogDown - (1 : Rat)) / (q11EdgeS005G035082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082P00LogDown = N3.frac (-55854550411) (493901263477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-55854550411 : Int) * 493901263477 = (-55854550411 : Int) * 493901263477 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082P00LogDown = q11EdgeS005G035082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082P00LogH0 : Rat := ((273258490713768979215247594994993400006403647497801081502295573513578545771253223501915963340027710988689945722493711652 : Rat) / 272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435)
def q11EdgeS005G035082P00LogH1 : Rat := ((374680167809459252955947196315322150363865475538644376612748687688519673983454895587090608774377 : Rat) / 1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515)
def q11EdgeS005G035082P00LogH2 : Rat := ((922932961564046373833292880955349000133908742585575655080764661137606432 : Rat) / 4572475390374399121114452399396550579419800396551159635238746546383410035)
def q11EdgeS005G035082P00LogH3 : Rat := ((540936640097193501135641687707929845724121494685 : Rat) / 3748876193331878377900639854842132776477994995983)
def q11EdgeS005G035082P00LogH4 : Rat := ((246490965083680107076828 : Rat) / 2195446122577592767165761)
def q11EdgeS005G035082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P00LogP1 : Rat := ((3119730801614940268921 : Rat) / 243938458064176974129529)
def q11EdgeS005G035082P00LogP2 : Rat := ((9732720274544997796834285005782631798504241 : Rat) / 59505971322728228220645077060986234547269761841)
def q11EdgeS005G035082P00LogP3 : Rat := ((30363467224000247510222629121453167276564436015070364846098993961 : Rat) / 14515794890077457527347467934592224061650159989051300429329354115502889)
def q11EdgeS005G035082P00LogP4 : Rat := ((94725843942539257289365779986703880080229413152766448856774723922442392885164894986081 : Rat) / 3540960623061354282911684404204397731053386001488964014820009782612813327023185813504859709281)
def q11EdgeS005G035082P00LogP5 : Rat := ((295519133056509731065091963329031667411060655179770419237407558254206309973574435879941399575050374691888601 : Rat) / 863776474455554141465061466507995472547960389945667165527817574168388296409994897681126643774791894371645268977458649)
def q11EdgeS005G035082P00LogP6 : Rat := ((921940141862937296713064808605963630011824458007852640149713764080741528648833265215417670332955000577278345935651189816314469521 : Rat) / 210708301290798827259330820267328104278644231497567065402324279591942040389301501013267512719442587993898760139361343646277452348329367346321)
theorem q11EdgeS005G035082P00LogH6_exact : hsum (q11EdgeS005G035082P00LogY ^ 2) 6 0 = q11EdgeS005G035082P00LogH6 := by
  have hBridge1 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge8 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082P00LogH5_exact : hsum (q11EdgeS005G035082P00LogY ^ 2) 5 1 = q11EdgeS005G035082P00LogH5 := by
  have hBridge1 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge8 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3119730801614940268921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 243938458064176974129529 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH6)) = q11EdgeS005G035082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P00LogY ^ 2) 5 0 q11EdgeS005G035082P00LogH6 q11EdgeS005G035082P00LogH5 q11EdgeS005G035082P00LogH6_exact hBridge32
theorem q11EdgeS005G035082P00LogH4_exact : hsum (q11EdgeS005G035082P00LogY ^ 2) 4 2 = q11EdgeS005G035082P00LogH4 := by
  have hBridge1 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge8 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P00LogH4 = N3.frac (246490965083680107076828) (2195446122577592767165761) := by simp only [q11EdgeS005G035082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3119730801614940268921 : Int) * (1 : Int) * (243938458064176974129529 : Int) = (283611891055903660811 : Int) * 243938458064176974129529 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH5) = N3.frac (283611891055903660811) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2195446122577592767165761 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 243938458064176974129529 + (283611891055903660811 : Int) * 9) * (2195446122577592767165761 : Int) = (246490965083680107076828 : Int) * 9 * 243938458064176974129529 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH5)) = N3.frac (246490965083680107076828) (2195446122577592767165761) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2195446122577592767165761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2195446122577592767165761 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (246490965083680107076828 : Int) * 2195446122577592767165761 = (246490965083680107076828 : Int) * 2195446122577592767165761 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH5)) = q11EdgeS005G035082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P00LogY ^ 2) 4 1 q11EdgeS005G035082P00LogH5 q11EdgeS005G035082P00LogH4 q11EdgeS005G035082P00LogH5_exact hBridge32
theorem q11EdgeS005G035082P00LogH3_exact : hsum (q11EdgeS005G035082P00LogY ^ 2) 3 3 = q11EdgeS005G035082P00LogH3 := by
  have hBridge1 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge8 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P00LogH3 = N3.frac (540936640097193501135641687707929845724121494685) (3748876193331878377900639854842132776477994995983) := by simp only [q11EdgeS005G035082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P00LogH4 = N3.frac (246490965083680107076828) (2195446122577592767165761) := by simp only [q11EdgeS005G035082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2195446122577592767165761 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (535553741904554053985805693548876110925427856569 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3119730801614940268921 : Int) * (246490965083680107076828 : Int) * (535553741904554053985805693548876110925427856569 : Int) = (768985456091349592833713451293390685527662588 : Int) * 243938458064176974129529 * 2195446122577592767165761 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH4) = N3.frac (768985456091349592833713451293390685527662588) (535553741904554053985805693548876110925427856569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (535553741904554053985805693548876110925427856569 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3748876193331878377900639854842132776477994995983 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 535553741904554053985805693548876110925427856569 + (768985456091349592833713451293390685527662588 : Int) * 7) * (3748876193331878377900639854842132776477994995983 : Int) = (540936640097193501135641687707929845724121494685 : Int) * 7 * 535553741904554053985805693548876110925427856569 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH4)) = N3.frac (540936640097193501135641687707929845724121494685) (3748876193331878377900639854842132776477994995983) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3748876193331878377900639854842132776477994995983 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3748876193331878377900639854842132776477994995983 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (540936640097193501135641687707929845724121494685 : Int) * 3748876193331878377900639854842132776477994995983 = (540936640097193501135641687707929845724121494685 : Int) * 3748876193331878377900639854842132776477994995983 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH4)) = q11EdgeS005G035082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P00LogY ^ 2) 3 2 q11EdgeS005G035082P00LogH4 q11EdgeS005G035082P00LogH3 q11EdgeS005G035082P00LogH4_exact hBridge32
theorem q11EdgeS005G035082P00LogH2_exact : hsum (q11EdgeS005G035082P00LogY ^ 2) 2 4 = q11EdgeS005G035082P00LogH2 := by
  have hBridge1 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge8 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P00LogH2 = N3.frac (922932961564046373833292880955349000133908742585575655080764661137606432) (4572475390374399121114452399396550579419800396551159635238746546383410035) := by simp only [q11EdgeS005G035082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P00LogH3 = N3.frac (540936640097193501135641687707929845724121494685) (3748876193331878377900639854842132776477994995983) := by simp only [q11EdgeS005G035082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3748876193331878377900639854842132776477994995983 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (914495078074879824222890479879310115883960079310231927047749309276682007 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3119730801614940268921 : Int) * (540936640097193501135641687707929845724121494685 : Int) * (914495078074879824222890479879310115883960079310231927047749309276682007 : Int) = (1687576697833309922080480215207776849989732655068745606603070372184885 : Int) * 243938458064176974129529 * 3748876193331878377900639854842132776477994995983 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH3) = N3.frac (1687576697833309922080480215207776849989732655068745606603070372184885) (914495078074879824222890479879310115883960079310231927047749309276682007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (914495078074879824222890479879310115883960079310231927047749309276682007 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4572475390374399121114452399396550579419800396551159635238746546383410035 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 914495078074879824222890479879310115883960079310231927047749309276682007 + (1687576697833309922080480215207776849989732655068745606603070372184885 : Int) * 5) * (4572475390374399121114452399396550579419800396551159635238746546383410035 : Int) = (922932961564046373833292880955349000133908742585575655080764661137606432 : Int) * 5 * 914495078074879824222890479879310115883960079310231927047749309276682007 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH3)) = N3.frac (922932961564046373833292880955349000133908742585575655080764661137606432) (4572475390374399121114452399396550579419800396551159635238746546383410035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4572475390374399121114452399396550579419800396551159635238746546383410035 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4572475390374399121114452399396550579419800396551159635238746546383410035 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (922932961564046373833292880955349000133908742585575655080764661137606432 : Int) * 4572475390374399121114452399396550579419800396551159635238746546383410035 = (922932961564046373833292880955349000133908742585575655080764661137606432 : Int) * 4572475390374399121114452399396550579419800396551159635238746546383410035 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH3)) = q11EdgeS005G035082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P00LogY ^ 2) 2 3 q11EdgeS005G035082P00LogH3 q11EdgeS005G035082P00LogH2 q11EdgeS005G035082P00LogH3_exact hBridge32
theorem q11EdgeS005G035082P00LogH1_exact : hsum (q11EdgeS005G035082P00LogY ^ 2) 1 5 = q11EdgeS005G035082P00LogH1 := by
  have hBridge1 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge8 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P00LogH1 = N3.frac (374680167809459252955947196315322150363865475538644376612748687688519673983454895587090608774377) (1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515) := by simp only [q11EdgeS005G035082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P00LogH2 = N3.frac (922932961564046373833292880955349000133908742585575655080764661137606432) (4572475390374399121114452399396550579419800396551159635238746546383410035) := by simp only [q11EdgeS005G035082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4572475390374399121114452399396550579419800396551159635238746546383410035 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3119730801614940268921 : Int) * (922932961564046373833292880955349000133908742585575655080764661137606432 : Int) * (1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 : Int) = (2879302388017053250220333873860388603259945382303155056647660514174274646020385169080339299872 : Int) * 243938458064176974129529 * 4572475390374399121114452399396550579419800396551159635238746546383410035 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH2) = N3.frac (2879302388017053250220333873860388603259945382303155056647660514174274646020385169080339299872) (1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 + (2879302388017053250220333873860388603259945382303155056647660514174274646020385169080339299872 : Int) * 3) * (1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 : Int) = (374680167809459252955947196315322150363865475538644376612748687688519673983454895587090608774377 : Int) * 3 * 1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH2)) = N3.frac (374680167809459252955947196315322150363865475538644376612748687688519673983454895587090608774377) (1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (374680167809459252955947196315322150363865475538644376612748687688519673983454895587090608774377 : Int) * 1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 = (374680167809459252955947196315322150363865475538644376612748687688519673983454895587090608774377 : Int) * 1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH2)) = q11EdgeS005G035082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P00LogY ^ 2) 1 4 q11EdgeS005G035082P00LogH2 q11EdgeS005G035082P00LogH1 q11EdgeS005G035082P00LogH2_exact hBridge32
theorem q11EdgeS005G035082P00LogH0_exact : hsum (q11EdgeS005G035082P00LogY ^ 2) 0 6 = q11EdgeS005G035082P00LogH0 := by
  have hBridge1 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge8 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P00LogH0 = N3.frac (273258490713768979215247594994993400006403647497801081502295573513578545771253223501915963340027710988689945722493711652) (272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435) := by simp only [q11EdgeS005G035082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P00LogH1 = N3.frac (374680167809459252955947196315322150363865475538644376612748687688519673983454895587090608774377) (1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515) := by simp only [q11EdgeS005G035082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3119730801614940268921 : Int) * (374680167809459252955947196315322150363865475538644376612748687688519673983454895587090608774377 : Int) * (272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 : Int) = (1168901260269424653753233044974826153796124664915924361033037650536232402104830732361070550968264261621685994594237217 : Int) * 243938458064176974129529 * 1115402596264326599117180587324385285281816590469023664668303081523036198012303531254030808423515 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH1) = N3.frac (1168901260269424653753233044974826153796124664915924361033037650536232402104830732361070550968264261621685994594237217) (272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 + (1168901260269424653753233044974826153796124664915924361033037650536232402104830732361070550968264261621685994594237217 : Int) * 1) * (272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 : Int) = (273258490713768979215247594994993400006403647497801081502295573513578545771253223501915963340027710988689945722493711652 : Int) * 1 * 272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH1)) = N3.frac (273258490713768979215247594994993400006403647497801081502295573513578545771253223501915963340027710988689945722493711652) (272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (273258490713768979215247594994993400006403647497801081502295573513578545771253223501915963340027710988689945722493711652 : Int) * 272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 = (273258490713768979215247594994993400006403647497801081502295573513578545771253223501915963340027710988689945722493711652 : Int) * 272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P00LogY ^ 2) * q11EdgeS005G035082P00LogH1)) = q11EdgeS005G035082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P00LogY ^ 2) 0 5 q11EdgeS005G035082P00LogH1 q11EdgeS005G035082P00LogH0 q11EdgeS005G035082P00LogH1_exact hBridge32
theorem q11EdgeS005G035082P00LogP0_exact : (q11EdgeS005G035082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P00LogP0 := by
  have hBridge1 : q11EdgeS005G035082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082P00LogP1_exact : (q11EdgeS005G035082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P00LogP1 := by
  have hBridge1 : q11EdgeS005G035082P00LogP1 = N3.frac (3119730801614940268921) (243938458064176974129529) := by simp only [q11EdgeS005G035082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge10 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3119730801614940268921 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 1 * 243938458064176974129529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P00LogP0 * (q11EdgeS005G035082P00LogY ^ 2)) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3119730801614940268921 : Int) * 243938458064176974129529 = (3119730801614940268921 : Int) * 243938458064176974129529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P00LogP0 * (q11EdgeS005G035082P00LogY ^ 2)) = q11EdgeS005G035082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P00LogY ^ 2) 0 q11EdgeS005G035082P00LogP0 q11EdgeS005G035082P00LogP1 q11EdgeS005G035082P00LogP0_exact hBridge19
theorem q11EdgeS005G035082P00LogP2_exact : (q11EdgeS005G035082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P00LogP2 := by
  have hBridge1 : q11EdgeS005G035082P00LogP2 = N3.frac (9732720274544997796834285005782631798504241) (59505971322728228220645077060986234547269761841) := by simp only [q11EdgeS005G035082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P00LogP1 = N3.frac (3119730801614940268921) (243938458064176974129529) := by simp only [q11EdgeS005G035082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge10 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge9.trans hBridge8
  have hInt11 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (59505971322728228220645077060986234547269761841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3119730801614940268921 : Int) * (3119730801614940268921 : Int) * (59505971322728228220645077060986234547269761841 : Int) = (9732720274544997796834285005782631798504241 : Int) * 243938458064176974129529 * 243938458064176974129529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P00LogP1 * (q11EdgeS005G035082P00LogY ^ 2)) = N3.frac (9732720274544997796834285005782631798504241) (59505971322728228220645077060986234547269761841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59505971322728228220645077060986234547269761841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (59505971322728228220645077060986234547269761841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9732720274544997796834285005782631798504241 : Int) * 59505971322728228220645077060986234547269761841 = (9732720274544997796834285005782631798504241 : Int) * 59505971322728228220645077060986234547269761841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P00LogP1 * (q11EdgeS005G035082P00LogY ^ 2)) = q11EdgeS005G035082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P00LogY ^ 2) 1 q11EdgeS005G035082P00LogP1 q11EdgeS005G035082P00LogP2 q11EdgeS005G035082P00LogP1_exact hBridge19
theorem q11EdgeS005G035082P00LogP3_exact : (q11EdgeS005G035082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P00LogP3 := by
  have hBridge1 : q11EdgeS005G035082P00LogP3 = N3.frac (30363467224000247510222629121453167276564436015070364846098993961) (14515794890077457527347467934592224061650159989051300429329354115502889) := by simp only [q11EdgeS005G035082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P00LogP2 = N3.frac (9732720274544997796834285005782631798504241) (59505971322728228220645077060986234547269761841) := by simp only [q11EdgeS005G035082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge10 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge9.trans hBridge8
  have hInt11 : (59505971322728228220645077060986234547269761841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14515794890077457527347467934592224061650159989051300429329354115502889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9732720274544997796834285005782631798504241 : Int) * (3119730801614940268921 : Int) * (14515794890077457527347467934592224061650159989051300429329354115502889 : Int) = (30363467224000247510222629121453167276564436015070364846098993961 : Int) * 59505971322728228220645077060986234547269761841 * 243938458064176974129529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P00LogP2 * (q11EdgeS005G035082P00LogY ^ 2)) = N3.frac (30363467224000247510222629121453167276564436015070364846098993961) (14515794890077457527347467934592224061650159989051300429329354115502889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14515794890077457527347467934592224061650159989051300429329354115502889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14515794890077457527347467934592224061650159989051300429329354115502889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30363467224000247510222629121453167276564436015070364846098993961 : Int) * 14515794890077457527347467934592224061650159989051300429329354115502889 = (30363467224000247510222629121453167276564436015070364846098993961 : Int) * 14515794890077457527347467934592224061650159989051300429329354115502889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P00LogP2 * (q11EdgeS005G035082P00LogY ^ 2)) = q11EdgeS005G035082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P00LogY ^ 2) 2 q11EdgeS005G035082P00LogP2 q11EdgeS005G035082P00LogP3 q11EdgeS005G035082P00LogP2_exact hBridge19
theorem q11EdgeS005G035082P00LogP4_exact : (q11EdgeS005G035082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P00LogP4 := by
  have hBridge1 : q11EdgeS005G035082P00LogP4 = N3.frac (94725843942539257289365779986703880080229413152766448856774723922442392885164894986081) (3540960623061354282911684404204397731053386001488964014820009782612813327023185813504859709281) := by simp only [q11EdgeS005G035082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P00LogP3 = N3.frac (30363467224000247510222629121453167276564436015070364846098993961) (14515794890077457527347467934592224061650159989051300429329354115502889) := by simp only [q11EdgeS005G035082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge10 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge9.trans hBridge8
  have hInt11 : (14515794890077457527347467934592224061650159989051300429329354115502889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3540960623061354282911684404204397731053386001488964014820009782612813327023185813504859709281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30363467224000247510222629121453167276564436015070364846098993961 : Int) * (3119730801614940268921 : Int) * (3540960623061354282911684404204397731053386001488964014820009782612813327023185813504859709281 : Int) = (94725843942539257289365779986703880080229413152766448856774723922442392885164894986081 : Int) * 14515794890077457527347467934592224061650159989051300429329354115502889 * 243938458064176974129529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P00LogP3 * (q11EdgeS005G035082P00LogY ^ 2)) = N3.frac (94725843942539257289365779986703880080229413152766448856774723922442392885164894986081) (3540960623061354282911684404204397731053386001488964014820009782612813327023185813504859709281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3540960623061354282911684404204397731053386001488964014820009782612813327023185813504859709281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3540960623061354282911684404204397731053386001488964014820009782612813327023185813504859709281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (94725843942539257289365779986703880080229413152766448856774723922442392885164894986081 : Int) * 3540960623061354282911684404204397731053386001488964014820009782612813327023185813504859709281 = (94725843942539257289365779986703880080229413152766448856774723922442392885164894986081 : Int) * 3540960623061354282911684404204397731053386001488964014820009782612813327023185813504859709281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P00LogP3 * (q11EdgeS005G035082P00LogY ^ 2)) = q11EdgeS005G035082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P00LogY ^ 2) 3 q11EdgeS005G035082P00LogP3 q11EdgeS005G035082P00LogP4 q11EdgeS005G035082P00LogP3_exact hBridge19
theorem q11EdgeS005G035082P00LogP5_exact : (q11EdgeS005G035082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P00LogP5 := by
  have hBridge1 : q11EdgeS005G035082P00LogP5 = N3.frac (295519133056509731065091963329031667411060655179770419237407558254206309973574435879941399575050374691888601) (863776474455554141465061466507995472547960389945667165527817574168388296409994897681126643774791894371645268977458649) := by simp only [q11EdgeS005G035082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P00LogP4 = N3.frac (94725843942539257289365779986703880080229413152766448856774723922442392885164894986081) (3540960623061354282911684404204397731053386001488964014820009782612813327023185813504859709281) := by simp only [q11EdgeS005G035082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge10 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge9.trans hBridge8
  have hInt11 : (3540960623061354282911684404204397731053386001488964014820009782612813327023185813504859709281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (863776474455554141465061466507995472547960389945667165527817574168388296409994897681126643774791894371645268977458649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (94725843942539257289365779986703880080229413152766448856774723922442392885164894986081 : Int) * (3119730801614940268921 : Int) * (863776474455554141465061466507995472547960389945667165527817574168388296409994897681126643774791894371645268977458649 : Int) = (295519133056509731065091963329031667411060655179770419237407558254206309973574435879941399575050374691888601 : Int) * 3540960623061354282911684404204397731053386001488964014820009782612813327023185813504859709281 * 243938458064176974129529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P00LogP4 * (q11EdgeS005G035082P00LogY ^ 2)) = N3.frac (295519133056509731065091963329031667411060655179770419237407558254206309973574435879941399575050374691888601) (863776474455554141465061466507995472547960389945667165527817574168388296409994897681126643774791894371645268977458649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (863776474455554141465061466507995472547960389945667165527817574168388296409994897681126643774791894371645268977458649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (863776474455554141465061466507995472547960389945667165527817574168388296409994897681126643774791894371645268977458649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (295519133056509731065091963329031667411060655179770419237407558254206309973574435879941399575050374691888601 : Int) * 863776474455554141465061466507995472547960389945667165527817574168388296409994897681126643774791894371645268977458649 = (295519133056509731065091963329031667411060655179770419237407558254206309973574435879941399575050374691888601 : Int) * 863776474455554141465061466507995472547960389945667165527817574168388296409994897681126643774791894371645268977458649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P00LogP4 * (q11EdgeS005G035082P00LogY ^ 2)) = q11EdgeS005G035082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P00LogY ^ 2) 4 q11EdgeS005G035082P00LogP4 q11EdgeS005G035082P00LogP5 q11EdgeS005G035082P00LogP4_exact hBridge19
theorem q11EdgeS005G035082P00LogP6_exact : (q11EdgeS005G035082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P00LogP6 := by
  have hBridge1 : q11EdgeS005G035082P00LogP6 = N3.frac (921940141862937296713064808605963630011824458007852640149713764080741528648833265215417670332955000577278345935651189816314469521) (210708301290798827259330820267328104278644231497567065402324279591942040389301501013267512719442587993898760139361343646277452348329367346321) := by simp only [q11EdgeS005G035082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P00LogP5 = N3.frac (295519133056509731065091963329031667411060655179770419237407558254206309973574435879941399575050374691888601) (863776474455554141465061466507995472547960389945667165527817574168388296409994897681126643774791894371645268977458649) := by simp only [q11EdgeS005G035082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge10 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge9.trans hBridge8
  have hInt11 : (863776474455554141465061466507995472547960389945667165527817574168388296409994897681126643774791894371645268977458649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (210708301290798827259330820267328104278644231497567065402324279591942040389301501013267512719442587993898760139361343646277452348329367346321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (295519133056509731065091963329031667411060655179770419237407558254206309973574435879941399575050374691888601 : Int) * (3119730801614940268921 : Int) * (210708301290798827259330820267328104278644231497567065402324279591942040389301501013267512719442587993898760139361343646277452348329367346321 : Int) = (921940141862937296713064808605963630011824458007852640149713764080741528648833265215417670332955000577278345935651189816314469521 : Int) * 863776474455554141465061466507995472547960389945667165527817574168388296409994897681126643774791894371645268977458649 * 243938458064176974129529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P00LogP5 * (q11EdgeS005G035082P00LogY ^ 2)) = N3.frac (921940141862937296713064808605963630011824458007852640149713764080741528648833265215417670332955000577278345935651189816314469521) (210708301290798827259330820267328104278644231497567065402324279591942040389301501013267512719442587993898760139361343646277452348329367346321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210708301290798827259330820267328104278644231497567065402324279591942040389301501013267512719442587993898760139361343646277452348329367346321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (210708301290798827259330820267328104278644231497567065402324279591942040389301501013267512719442587993898760139361343646277452348329367346321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (921940141862937296713064808605963630011824458007852640149713764080741528648833265215417670332955000577278345935651189816314469521 : Int) * 210708301290798827259330820267328104278644231497567065402324279591942040389301501013267512719442587993898760139361343646277452348329367346321 = (921940141862937296713064808605963630011824458007852640149713764080741528648833265215417670332955000577278345935651189816314469521 : Int) * 210708301290798827259330820267328104278644231497567065402324279591942040389301501013267512719442587993898760139361343646277452348329367346321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P00LogP5 * (q11EdgeS005G035082P00LogY ^ 2)) = q11EdgeS005G035082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P00LogY ^ 2) 5 q11EdgeS005G035082P00LogP5 q11EdgeS005G035082P00LogP6 q11EdgeS005G035082P00LogP5_exact hBridge19
def q11EdgeS005G035082P00LogPositive : QI := ⟨((-1773999350785 : Rat) / 1099511627776), ((-443499837695 : Rat) / 274877906944)⟩
theorem q11EdgeS005G035082P00LogPositive_exact : logPos q11EdgeS005G035082P00LogArgument q11EdgeS005G035082P00LogK = q11EdgeS005G035082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082P00LogArgument q11EdgeS005G035082P00LogK q11EdgeS005G035082P00LogDown q11EdgeS005G035082P00LogUp q11EdgeS005G035082P00LogY q11EdgeS005G035082P00LogH0 q11EdgeS005G035082P00LogP6 q11EdgeS005G035082P00LogPositive
    q11EdgeS005G035082P00LogDown_exact q11EdgeS005G035082P00LogUp_exact q11EdgeS005G035082P00LogY_exact q11EdgeS005G035082P00LogH0_exact q11EdgeS005G035082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P00LogDown = N3.frac (219023356533) (274877906944) := by simp only [q11EdgeS005G035082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P00LogUp = N3.frac (876093426133) (1099511627776) := by simp only [q11EdgeS005G035082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P00LogY = N3.frac (-55854550411) (493901263477) := by simp only [q11EdgeS005G035082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082P00LogH0 = N3.frac (273258490713768979215247594994993400006403647497801081502295573513578545771253223501915963340027710988689945722493711652) (272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435) := by simp only [q11EdgeS005G035082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P00LogP6 = N3.frac (921940141862937296713064808605963630011824458007852640149713764080741528648833265215417670332955000577278345935651189816314469521) (210708301290798827259330820267328104278644231497567065402324279591942040389301501013267512719442587993898760139361343646277452348329367346321) := by simp only [q11EdgeS005G035082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (219023356533 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (493901263477 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-55854550411 : Int) * 1 < (0 : Int) * 493901263477 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G035082P00LogY) = N3.frac (55854550411) (493901263477) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-55854550411) (493901263477))
  have hInt18 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-55854550411 : Int) * (273258490713768979215247594994993400006403647497801081502295573513578545771253223501915963340027710988689945722493711652 : Int) * (134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495 : Int) = (-15262730144805984821386058014494370153269960251980204518420287723036329277788534046734015129461205717554721224205878834097132088972 : Int) * 493901263477 * 272089589453499554561494361950018573852607522832885157141262535863042313369148392769554892789059446727068259727899474435 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogH0) = N3.frac (-15262730144805984821386058014494370153269960251980204518420287723036329277788534046734015129461205717554721224205878834097132088972) (134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-15262730144805984821386058014494370153269960251980204518420287723036329277788534046734015129461205717554721224205878834097132088972 : Int) * (134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495 : Int) = (-30525460289611969642772116028988740306539920503960409036840575446072658555577068093468030258922411435109442448411757668194264177944 : Int) * 1 * 134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogH0)) = N3.frac (-30525460289611969642772116028988740306539920503960409036840575446072658555577068093468030258922411435109442448411757668194264177944) (134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (210708301290798827259330820267328104278644231497567065402324279591942040389301501013267512719442587993898760139361343646277452348329367346321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104069096232617930778013361267560149606133595605226053453751055022933979736429376303945420272329862433349348400054332226748819882536535242492008527618117 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55854550411 : Int) * (921940141862937296713064808605963630011824458007852640149713764080741528648833265215417670332955000577278345935651189816314469521 : Int) * (104069096232617930778013361267560149606133595605226053453751055022933979736429376303945420272329862433349348400054332226748819882536535242492008527618117 : Int) = (51494552129607922691791942954591862207728001715882357923101630023068338786177458328308279042032214234338127474241526343707466368089417523131 : Int) * 493901263477 * 210708301290798827259330820267328104278644231497567065402324279591942040389301501013267512719442587993898760139361343646277452348329367346321 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G035082P00LogY) * q11EdgeS005G035082P00LogP6) = N3.frac (51494552129607922691791942954591862207728001715882357923101630023068338786177458328308279042032214234338127474241526343707466368089417523131) (104069096232617930778013361267560149606133595605226053453751055022933979736429376303945420272329862433349348400054332226748819882536535242492008527618117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (493901263477 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-55854550411 : Int) * (-55854550411 : Int) * (243938458064176974129529 : Int) = (3119730801614940268921 : Int) * 493901263477 * 493901263477 := by decide +kernel
  have hBridge37 : (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) = N3.frac (3119730801614940268921) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G035082P00LogY ^ 2) = (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogY) := pow_two q11EdgeS005G035082P00LogY
  have hBridge39 : (q11EdgeS005G035082P00LogY ^ 2) = N3.frac (3119730801614940268921) (243938458064176974129529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 243938458064176974129529 - (3119730801614940268921 : Int) * 1) * (243938458064176974129529 : Int) = (240818727262562033860608 : Int) * 1 * 243938458064176974129529 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G035082P00LogY ^ 2)) = N3.frac (240818727262562033860608) (243938458064176974129529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (104069096232617930778013361267560149606133595605226053453751055022933979736429376303945420272329862433349348400054332226748819882536535242492008527618117 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (243938458064176974129529 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (102738155766774239310174732017617703703357732767525437224814588746705483903246998226851352313094695271970474098226636953700744862857966663767510571024384 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (240818727262562033860608 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (51494552129607922691791942954591862207728001715882357923101630023068338786177458328308279042032214234338127474241526343707466368089417523131 : Int) * 243938458064176974129529 * (102738155766774239310174732017617703703357732767525437224814588746705483903246998226851352313094695271970474098226636953700744862857966663767510571024384 : Int) = (51494552129607922691791942954591862207728001715882357923101630023068338786177458328308279042032214234338127474241526343707466368089417523131 : Int) * 104069096232617930778013361267560149606133595605226053453751055022933979736429376303945420272329862433349348400054332226748819882536535242492008527618117 * (240818727262562033860608 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G035082P00LogY) * q11EdgeS005G035082P00LogP6) / ((1 : Rat) - (q11EdgeS005G035082P00LogY ^ 2))) = N3.frac (51494552129607922691791942954591862207728001715882357923101630023068338786177458328308279042032214234338127474241526343707466368089417523131) (102738155766774239310174732017617703703357732767525437224814588746705483903246998226851352313094695271970474098226636953700744862857966663767510571024384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (102738155766774239310174732017617703703357732767525437224814588746705483903246998226851352313094695271970474098226636953700744862857966663767510571024384 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (51369077883387119655087366008808851851678866383762718612407294373352741951623499113425676156547347635985237049113318476850372431428983331883755285512192 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (51494552129607922691791942954591862207728001715882357923101630023068338786177458328308279042032214234338127474241526343707466368089417523131 : Int) * (51369077883387119655087366008808851851678866383762718612407294373352741951623499113425676156547347635985237049113318476850372431428983331883755285512192 : Int) = (51494552129607922691791942954591862207728001715882357923101630023068338786177458328308279042032214234338127474241526343707466368089417523131 : Int) * 1 * 102738155766774239310174732017617703703357732767525437224814588746705483903246998226851352313094695271970474098226636953700744862857966663767510571024384 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G035082P00LogY) * q11EdgeS005G035082P00LogP6) / ((1 : Rat) - (q11EdgeS005G035082P00LogY ^ 2)))) = N3.frac (51494552129607922691791942954591862207728001715882357923101630023068338786177458328308279042032214234338127474241526343707466368089417523131) (51369077883387119655087366008808851851678866383762718612407294373352741951623499113425676156547347635985237049113318476850372431428983331883755285512192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS005G035082P00LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G035082P00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G035082P00LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G035082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((876093426133 : Int) * 274877906944 - (219023356533 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G035082P00LogUp - q11EdgeS005G035082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (876093426132 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (219023356533 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (876093426132 : Int) = (1 : Int) * 1099511627776 * (219023356533 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P00LogUp - q11EdgeS005G035082P00LogDown) / q11EdgeS005G035082P00LogDown) = N3.frac (1) (876093426132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (51369077883387119655087366008808851851678866383762718612407294373352741951623499113425676156547347635985237049113318476850372431428983331883755285512192 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-30525460289611969642772116028988740306539920503960409036840575446072658555577068093468030258922411435109442448411757668194264177944 : Int) * 51369077883387119655087366008808851851678866383762718612407294373352741951623499113425676156547347635985237049113318476850372431428983331883755285512192 - (51494552129607922691791942954591862207728001715882357923101630023068338786177458328308279042032214234338127474241526343707466368089417523131 : Int) * 134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495) * (5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160 : Int) = (-1225183749346779059891403597326016828770987020684319890773531136609836982693712398609572813649413198740216441968232853482326501789647107651546006473933747 : Int) * 134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495 * 51369077883387119655087366008808851851678866383762718612407294373352741951623499113425676156547347635985237049113318476850372431428983331883755285512192 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P00LogY) * q11EdgeS005G035082P00LogP6) / ((1 : Rat) - (q11EdgeS005G035082P00LogY ^ 2))))) = N3.frac (-1225183749346779059891403597326016828770987020684319890773531136609836982693712398609572813649413198740216441968232853482326501789647107651546006473933747) (5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G035082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (514388387466015583399216979115002579157474610356815858297611800117687025539442768755883788722750806978077878013315052039078627138141942009715490816000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1225183749346779059891403597326016828770987020684319890773531136609836982693712398609572813649413198740216441968232853482326501789647107651546006473933747 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160) * (514388387466015583399216979115002579157474610356815858297611800117687025539442768755883788722750806978077878013315052039078627138141942009715490816000000000000000000000 : Int) = (-829936348432724410991531099479605662010034780593672738895155623615791410804165556875803048754856844533481894086946792421322366415037384750811797374319794607183478282051 : Int) * 5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P00LogY) * q11EdgeS005G035082P00LogP6) / ((1 : Rat) - (q11EdgeS005G035082P00LogY ^ 2))))) + ((q11EdgeS005G035082P00LogK : Rat) * L2.hi)) = N3.frac (-829936348432724410991531099479605662010034780593672738895155623615791410804165556875803048754856844533481894086946792421322366415037384750811797374319794607183478282051) (514388387466015583399216979115002579157474610356815858297611800117687025539442768755883788722750806978077878013315052039078627138141942009715490816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (51369077883387119655087366008808851851678866383762718612407294373352741951623499113425676156547347635985237049113318476850372431428983331883755285512192 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-30525460289611969642772116028988740306539920503960409036840575446072658555577068093468030258922411435109442448411757668194264177944 : Int) * 51369077883387119655087366008808851851678866383762718612407294373352741951623499113425676156547347635985237049113318476850372431428983331883755285512192 + (51494552129607922691791942954591862207728001715882357923101630023068338786177458328308279042032214234338127474241526343707466368089417523131 : Int) * 134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495) * (5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160 : Int) = (-1225183749335965203944185933560740520750522729620697010413195841445985640388868047464475547400468460141389676979021846712735781257468539714247228794076237 : Int) * 134385392010021643937178764060326127149420491098157105437309255833721623202135359900387012847423737180961585855633146650690760710495 * 51369077883387119655087366008808851851678866383762718612407294373352741951623499113425676156547347635985237049113318476850372431428983331883755285512192 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P00LogY) * q11EdgeS005G035082P00LogP6) / ((1 : Rat) - (q11EdgeS005G035082P00LogY ^ 2))))) = N3.frac (-1225183749335965203944185933560740520750522729620697010413195841445985640388868047464475547400468460141389676979021846712735781257468539714247228794076237) (5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (876093426132 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1225183749335965203944185933560740520750522729620697010413195841445985640388868047464475547400468460141389676979021846712735781257468539714247228794076237 : Int) * 876093426132 + (1 : Int) * 5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160) * (5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160 : Int) = (-1225183749329808608064258651801142233068978186823885290790594839912937458713732777217849348273670038403546297895861001431858548806926793014930559471713357 : Int) * 5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160 * 876093426132 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P00LogY) * q11EdgeS005G035082P00LogP6) / ((1 : Rat) - (q11EdgeS005G035082P00LogY ^ 2))))) + ((q11EdgeS005G035082P00LogUp - q11EdgeS005G035082P00LogDown) / q11EdgeS005G035082P00LogDown)) = N3.frac (-1225183749329808608064258651801142233068978186823885290790594839912937458713732777217849348273670038403546297895861001431858548806926793014930559471713357) (5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G035082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (514388387466015583399216979115002579157474610356815858297611800117687025539442768755883788722750806978077878013315052039078627138141942009715490816000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1225183749329808608064258651801142233068978186823885290790594839912937458713732777217849348273670038403546297895861001431858548806926793014930559471713357 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160) * (514388387466015583399216979115002579157474610356815858297611800117687025539442768755883788722750806978077878013315052039078627138141942009715490816000000000000000000000 : Int) = (-829936348431105982585966557483566663327099334739267864201114480328372120749025523801411918194403039072505337684239998154237781915388898468772724840443330097248519956669 : Int) * 5393753177755647563784173430924929444426280970295085454302765909202037904920467406909695996437471501778449890156898440069289105300043249847794304978780160 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P00LogY) * q11EdgeS005G035082P00LogP6) / ((1 : Rat) - (q11EdgeS005G035082P00LogY ^ 2))))) + ((q11EdgeS005G035082P00LogUp - q11EdgeS005G035082P00LogDown) / q11EdgeS005G035082P00LogDown)) + ((q11EdgeS005G035082P00LogK : Rat) * L2.lo)) = N3.frac (-829936348431105982585966557483566663327099334739267864201114480328372120749025523801411918194403039072505337684239998154237781915388898468772724840443330097248519956669) (514388387466015583399216979115002579157474610356815858297611800117687025539442768755883788722750806978077878013315052039078627138141942009715490816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (514388387466015583399216979115002579157474610356815858297611800117687025539442768755883788722750806978077878013315052039078627138141942009715490816000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1773999350785 : Int) * 514388387466015583399216979115002579157474610356815858297611800117687025539442768755883788722750806978077878013315052039078627138141942009715490816000000000000000000000 ≤ (-829936348432724410991531099479605662010034780593672738895155623615791410804165556875803048754856844533481894086946792421322366415037384750811797374319794607183478282051 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-829936348432724410991531099479605662010034780593672738895155623615791410804165556875803048754856844533481894086946792421322366415037384750811797374319794607183478282051 : Int) * 1099511627776 < ((-1773999350785 : Int)+1) * 514388387466015583399216979115002579157474610356815858297611800117687025539442768755883788722750806978077878013315052039078627138141942009715490816000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P00LogY) * q11EdgeS005G035082P00LogP6) / ((1 : Rat) - (q11EdgeS005G035082P00LogY ^ 2))))) + ((q11EdgeS005G035082P00LogK : Rat) * L2.hi))) = N3.frac (-1773999350785) 1099511627776 := root129_rdn_cert (-1773999350785 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (514388387466015583399216979115002579157474610356815858297611800117687025539442768755883788722750806978077878013315052039078627138141942009715490816000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1773999350780 : Int)-1) * 514388387466015583399216979115002579157474610356815858297611800117687025539442768755883788722750806978077878013315052039078627138141942009715490816000000000000000000000 < (-829936348431105982585966557483566663327099334739267864201114480328372120749025523801411918194403039072505337684239998154237781915388898468772724840443330097248519956669 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-829936348431105982585966557483566663327099334739267864201114480328372120749025523801411918194403039072505337684239998154237781915388898468772724840443330097248519956669 : Int) * 1099511627776 ≤ (-1773999350780 : Int) * 514388387466015583399216979115002579157474610356815858297611800117687025539442768755883788722750806978077878013315052039078627138141942009715490816000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P00LogY) * q11EdgeS005G035082P00LogP6) / ((1 : Rat) - (q11EdgeS005G035082P00LogY ^ 2))))) + ((q11EdgeS005G035082P00LogUp - q11EdgeS005G035082P00LogDown) / q11EdgeS005G035082P00LogDown)) + ((q11EdgeS005G035082P00LogK : Rat) * L2.lo))) = N3.frac (-1773999350780) 1099511627776 := root129_rup_cert (-1773999350780 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G035082P00LogPositive.lo = N3.frac (-1773999350785) (1099511627776) := by simp only [q11EdgeS005G035082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G035082P00LogPositive.hi = N3.frac (-443499837695) (274877906944) := by simp only [q11EdgeS005G035082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1773999350785 : Int) * 1099511627776 = (-1773999350785 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082P00LogY) * q11EdgeS005G035082P00LogP6) / ((1 : Rat) - (q11EdgeS005G035082P00LogY ^ 2))))) + ((q11EdgeS005G035082P00LogK : Rat) * L2.hi))) = q11EdgeS005G035082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1773999350780 : Int) * 274877906944 = (-443499837695 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G035082P00LogY * q11EdgeS005G035082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082P00LogY) * q11EdgeS005G035082P00LogP6) / ((1 : Rat) - (q11EdgeS005G035082P00LogY ^ 2))))) + ((q11EdgeS005G035082P00LogUp - q11EdgeS005G035082P00LogDown) / q11EdgeS005G035082P00LogDown)) + ((q11EdgeS005G035082P00LogK : Rat) * L2.lo))) = q11EdgeS005G035082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G035082P00LogValue : QI := ⟨((-1773999350785 : Rat) / 1099511627776), ((-443499837695 : Rat) / 274877906944)⟩
theorem q11EdgeS005G035082P00LogValue_exact : logI q11EdgeS005G035082P00LogArgument = q11EdgeS005G035082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082P00LogArgument q11EdgeS005G035082P00LogK q11EdgeS005G035082P00LogPositive q11EdgeS005G035082P00LogValue q11EdgeS005G035082P00LogK_exact q11EdgeS005G035082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P00LogArgument = N3.frac (13179964223431205515482878634473848731361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 66164285611861082016257581382184025000000 < (13179964223431205515482878634473848731361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P00LogPositive.lo = N3.frac (-1773999350785) (1099511627776) := by simp only [q11EdgeS005G035082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082P00LogPositive.hi = N3.frac (-443499837695) (274877906944) := by simp only [q11EdgeS005G035082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082P00LogValue.lo = N3.frac (-1773999350785) (1099511627776) := by simp only [q11EdgeS005G035082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082P00LogValue.hi = N3.frac (-443499837695) (274877906944) := by simp only [q11EdgeS005G035082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1773999350785 : Int) * 1099511627776 = (-1773999350785 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P00LogPositive.lo = q11EdgeS005G035082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-443499837695 : Int) * 274877906944 = (-443499837695 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082P00LogPositive.hi = q11EdgeS005G035082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082P00AtanMagnitude : Rat := ((94951747153234250481 : Rat) / 64530070013750000000)
def q11EdgeS005G035082P00AtanReduced : Rat := ((64530070013750000000 : Rat) / 94951747153234250481)
def q11EdgeS005G035082P00AtanRatio : Rat := ((-26734961404702751443 : Rat) / 573397198654187001924)
def q11EdgeS005G035082P00AtanDown : Rat := ((-51265337539 : Rat) / 1099511627776)
def q11EdgeS005G035082P00AtanUp : Rat := ((-25632668769 : Rat) / 549755813888)
def q11EdgeS005G035082P00AtanIndex : Nat := 3
theorem q11EdgeS005G035082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082P00AtanArgument = q11EdgeS005G035082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082P00AtanArgument = N3.frac (-94951747153234250481) (64530070013750000000) := by simp only [q11EdgeS005G035082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-94951747153234250481 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G035082P00AtanArgument) = N3.frac (94951747153234250481) (64530070013750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-94951747153234250481) (64530070013750000000))
  have hBridge8 : q11EdgeS005G035082P00AtanMagnitude = N3.frac (94951747153234250481) (64530070013750000000) := by simp only [q11EdgeS005G035082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (94951747153234250481 : Int) * 64530070013750000000 = (94951747153234250481 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G035082P00AtanArgument) = q11EdgeS005G035082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G035082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082P00AtanMagnitude = q11EdgeS005G035082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G035082P00AtanMagnitude = N3.frac (94951747153234250481) (64530070013750000000) := by simp only [q11EdgeS005G035082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 64530070013750000000 < (94951747153234250481 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (94951747153234250481 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (94951747153234250481 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 64530070013750000000 * (94951747153234250481 : Int) = (64530070013750000000 : Int) * 1 * (94951747153234250481 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082P00AtanMagnitude) = N3.frac (64530070013750000000) (94951747153234250481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082P00AtanReduced = N3.frac (64530070013750000000) (94951747153234250481) := by simp only [q11EdgeS005G035082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (94951747153234250481 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (94951747153234250481 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (64530070013750000000 : Int) * 94951747153234250481 = (64530070013750000000 : Int) * 94951747153234250481 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082P00AtanMagnitude) = q11EdgeS005G035082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082P00AtanIndex_exact : atIdx q11EdgeS005G035082P00AtanReduced = q11EdgeS005G035082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G035082P00AtanReduced = N3.frac (64530070013750000000) (94951747153234250481) := by simp only [q11EdgeS005G035082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (94951747153234250481 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 94951747153234250481 ≤ (64530070013750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (94951747153234250481 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 94951747153234250481 ≤ (64530070013750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (94951747153234250481 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 94951747153234250481 ≤ (64530070013750000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G035082P00AtanIndex]
theorem q11EdgeS005G035082P00AtanRatio_exact : (q11EdgeS005G035082P00AtanReduced - (q11EdgeS005G035082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082P00AtanReduced * ((q11EdgeS005G035082P00AtanIndex : Rat) / 4)) = q11EdgeS005G035082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G035082P00AtanReduced = N3.frac (64530070013750000000) (94951747153234250481) := by simp only [q11EdgeS005G035082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G035082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G035082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G035082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (94951747153234250481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (379806988612937001924 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((64530070013750000000 : Int) * 4 - (3 : Int) * 94951747153234250481) * (379806988612937001924 : Int) = (-26734961404702751443 : Int) * 94951747153234250481 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P00AtanReduced - ((q11EdgeS005G035082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-26734961404702751443) (379806988612937001924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (94951747153234250481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31650582384411416827 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64530070013750000000 : Int) * (3 : Int) * (31650582384411416827 : Int) = (16132517503437500000 : Int) * 94951747153234250481 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P00AtanReduced * ((q11EdgeS005G035082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (16132517503437500000) (31650582384411416827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (31650582384411416827 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31650582384411416827 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 31650582384411416827 + (16132517503437500000 : Int) * 1) * (31650582384411416827 : Int) = (47783099887848916827 : Int) * 1 * 31650582384411416827 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082P00AtanReduced * ((q11EdgeS005G035082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (47783099887848916827) (31650582384411416827) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (379806988612937001924 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (31650582384411416827 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (573397198654187001924 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47783099887848916827 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-26734961404702751443 : Int) * 31650582384411416827 * (573397198654187001924 : Int) = (-26734961404702751443 : Int) * 379806988612937001924 * (47783099887848916827 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082P00AtanReduced - ((q11EdgeS005G035082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P00AtanReduced * ((q11EdgeS005G035082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-26734961404702751443) (573397198654187001924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082P00AtanRatio = N3.frac (-26734961404702751443) (573397198654187001924) := by simp only [q11EdgeS005G035082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (573397198654187001924 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (573397198654187001924 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-26734961404702751443 : Int) * 573397198654187001924 = (-26734961404702751443 : Int) * 573397198654187001924 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082P00AtanReduced - ((q11EdgeS005G035082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P00AtanReduced * ((q11EdgeS005G035082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082P00AtanDown_exact : rdn q11EdgeS005G035082P00AtanRatio = q11EdgeS005G035082P00AtanDown := by
  have hBridge1 : q11EdgeS005G035082P00AtanRatio = N3.frac (-26734961404702751443) (573397198654187001924) := by simp only [q11EdgeS005G035082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (573397198654187001924 : Nat) := by decide +kernel
  have hInt3 : (-51265337539 : Int) * 573397198654187001924 ≤ (-26734961404702751443 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-26734961404702751443 : Int) * 1099511627776 < ((-51265337539 : Int)+1) * 573397198654187001924 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082P00AtanRatio) = N3.frac (-51265337539) 1099511627776 := root129_rdn_cert (-51265337539 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-51265337539 : Int) * 1099511627776 = (-51265337539 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082P00AtanRatio) = q11EdgeS005G035082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082P00AtanUp_exact : rup q11EdgeS005G035082P00AtanRatio = q11EdgeS005G035082P00AtanUp := by
  have hBridge1 : q11EdgeS005G035082P00AtanRatio = N3.frac (-26734961404702751443) (573397198654187001924) := by simp only [q11EdgeS005G035082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (573397198654187001924 : Nat) := by decide +kernel
  have hInt3 : ((-51265337538 : Int)-1) * 573397198654187001924 < (-26734961404702751443 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-26734961404702751443 : Int) * 1099511627776 ≤ (-51265337538 : Int) * 573397198654187001924 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082P00AtanRatio) = N3.frac (-51265337538) 1099511627776 := root129_rup_cert (-51265337538 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P00AtanUp = N3.frac (-25632668769) (549755813888) := by simp only [q11EdgeS005G035082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-51265337538 : Int) * 549755813888 = (-25632668769 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082P00AtanRatio) = q11EdgeS005G035082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082P00AtanH0 : Rat := ((8941020492146532186089554576048169895156980515575146603280485705143030862059542125827768261031952897603640472973347990482573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G035082P00AtanH1 : Rat := ((2463852060910081353346631787115782664105503871537595279069569279536688391920552129018104563355795227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G035082P00AtanH2 : Rat := ((1222526918421977326130754741753619655205589176210028899643198777424025901693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G035082P00AtanH3 : Rat := ((144444451298208410118515762322310729426673621336815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G035082P00AtanH4 : Rat := ((13274530802264032498579247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G035082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P00AtanP1 : Rat := ((2628134832987602576521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G035082P00AtanP2 : Rat := ((6907092700362773688030929808094917660463441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G035082P00AtanP3 : Rat := ((18152770920497807112794854847694700403249759318675951786525468761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G035082P00AtanP4 : Rat := ((47707929571404712984832630052137175744480631616475496995517712204566509070750897560481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G035082P00AtanP5 : Rat := ((125382871516328031529603024519254897449618569028396976857844101263610038911005637654144046685096369028066601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G035082P00AtanP6 : Rat := ((329523092092070803362071013931255922373461000473917422564727940915842802484172170713536971008925097518462302887246431710786875121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G035082P00AtanH6_exact : hsum (-q11EdgeS005G035082P00AtanDown ^ 2) 6 0 = q11EdgeS005G035082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge8 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (-2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082P00AtanH5_exact : hsum (-q11EdgeS005G035082P00AtanDown ^ 2) 5 1 = q11EdgeS005G035082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge8 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (-2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2628134832987602576521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH6)) = q11EdgeS005G035082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P00AtanDown ^ 2) 5 0 q11EdgeS005G035082P00AtanH6 q11EdgeS005G035082P00AtanH5 q11EdgeS005G035082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_19cb8c969c268004 : q11EdgeS005G035082P00AtanH4 = N3.frac (13274530802264032498579247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanH4_exact : hsum (-q11EdgeS005G035082P00AtanDown ^ 2) 4 2 = q11EdgeS005G035082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge8 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (-2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P00AtanH4 = N3.frac (13274530802264032498579247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_19cb8c969c268004
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2628134832987602576521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2628134832987602576521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH5) = N3.frac (-2628134832987602576521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2628134832987602576521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13274530802264032498579247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH5)) = N3.frac (13274530802264032498579247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13274530802264032498579247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13274530802264032498579247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH5)) = q11EdgeS005G035082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P00AtanDown ^ 2) 4 1 q11EdgeS005G035082P00AtanH5 q11EdgeS005G035082P00AtanH4 q11EdgeS005G035082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_483f2fb915bd6f17 : q11EdgeS005G035082P00AtanH3 = N3.frac (144444451298208410118515762322310729426673621336815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanH3_exact : hsum (-q11EdgeS005G035082P00AtanDown ^ 2) 3 3 = q11EdgeS005G035082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge8 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (-2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P00AtanH3 = N3.frac (144444451298208410118515762322310729426673621336815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_483f2fb915bd6f17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P00AtanH4 = N3.frac (13274530802264032498579247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_19cb8c969c268004
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2628134832987602576521 : Int) * (13274530802264032498579247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-34887256792996969092719445228755645609100059687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH4) = N3.frac (-34887256792996969092719445228755645609100059687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-34887256792996969092719445228755645609100059687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144444451298208410118515762322310729426673621336815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH4)) = N3.frac (144444451298208410118515762322310729426673621336815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144444451298208410118515762322310729426673621336815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144444451298208410118515762322310729426673621336815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH4)) = q11EdgeS005G035082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P00AtanDown ^ 2) 3 2 q11EdgeS005G035082P00AtanH4 q11EdgeS005G035082P00AtanH3 q11EdgeS005G035082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_97e29a98a92feb3e : q11EdgeS005G035082P00AtanH2 = N3.frac (1222526918421977326130754741753619655205589176210028899643198777424025901693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanH2_exact : hsum (-q11EdgeS005G035082P00AtanDown ^ 2) 2 4 = q11EdgeS005G035082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge8 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (-2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P00AtanH2 = N3.frac (1222526918421977326130754741753619655205589176210028899643198777424025901693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97e29a98a92feb3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P00AtanH3 = N3.frac (144444451298208410118515762322310729426673621336815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_483f2fb915bd6f17
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2628134832987602576521 : Int) * (144444451298208410118515762322310729426673621336815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-379619493888602854094085252244575252571432864955007667014864014351920615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH3) = N3.frac (-379619493888602854094085252244575252571432864955007667014864014351920615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-379619493888602854094085252244575252571432864955007667014864014351920615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222526918421977326130754741753619655205589176210028899643198777424025901693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH3)) = N3.frac (1222526918421977326130754741753619655205589176210028899643198777424025901693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222526918421977326130754741753619655205589176210028899643198777424025901693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222526918421977326130754741753619655205589176210028899643198777424025901693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH3)) = q11EdgeS005G035082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P00AtanDown ^ 2) 2 3 q11EdgeS005G035082P00AtanH3 q11EdgeS005G035082P00AtanH2 q11EdgeS005G035082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2b5c8caf8b27ff55 : q11EdgeS005G035082P00AtanH1 = N3.frac (2463852060910081353346631787115782664105503871537595279069569279536688391920552129018104563355795227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanH1_exact : hsum (-q11EdgeS005G035082P00AtanDown ^ 2) 1 5 = q11EdgeS005G035082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge8 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (-2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P00AtanH1 = N3.frac (2463852060910081353346631787115782664105503871537595279069569279536688391920552129018104563355795227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b5c8caf8b27ff55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P00AtanH2 = N3.frac (1222526918421977326130754741753619655205589176210028899643198777424025901693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97e29a98a92feb3e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2628134832987602576521 : Int) * (1222526918421977326130754741753619655205589176210028899643198777424025901693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3212965578569791819618283510050028260619851784338670219263777497975391356087706258416647055950053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH2) = N3.frac (-3212965578569791819618283510050028260619851784338670219263777497975391356087706258416647055950053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3212965578569791819618283510050028260619851784338670219263777497975391356087706258416647055950053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463852060910081353346631787115782664105503871537595279069569279536688391920552129018104563355795227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH2)) = N3.frac (2463852060910081353346631787115782664105503871537595279069569279536688391920552129018104563355795227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463852060910081353346631787115782664105503871537595279069569279536688391920552129018104563355795227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463852060910081353346631787115782664105503871537595279069569279536688391920552129018104563355795227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH2)) = q11EdgeS005G035082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P00AtanDown ^ 2) 1 4 q11EdgeS005G035082P00AtanH2 q11EdgeS005G035082P00AtanH1 q11EdgeS005G035082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3e059037783b738f : q11EdgeS005G035082P00AtanH0 = N3.frac (8941020492146532186089554576048169895156980515575146603280485705143030862059542125827768261031952897603640472973347990482573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanH0_exact : hsum (-q11EdgeS005G035082P00AtanDown ^ 2) 0 6 = q11EdgeS005G035082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge8 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (-2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P00AtanH0 = N3.frac (8941020492146532186089554576048169895156980515575146603280485705143030862059542125827768261031952897603640472973347990482573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e059037783b738f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P00AtanH1 = N3.frac (2463852060910081353346631787115782664105503871537595279069569279536688391920552129018104563355795227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b5c8caf8b27ff55
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2628134832987602576521 : Int) * (2463852060910081353346631787115782664105503871537595279069569279536688391920552129018104563355795227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6475335424606077068205354942266249395450056578112868677748965270313148228812613563952888083724688321764017912222074065267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH1) = N3.frac (-6475335424606077068205354942266249395450056578112868677748965270313148228812613563952888083724688321764017912222074065267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6475335424606077068205354942266249395450056578112868677748965270313148228812613563952888083724688321764017912222074065267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941020492146532186089554576048169895156980515575146603280485705143030862059542125827768261031952897603640472973347990482573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH1)) = N3.frac (8941020492146532186089554576048169895156980515575146603280485705143030862059542125827768261031952897603640472973347990482573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941020492146532186089554576048169895156980515575146603280485705143030862059542125827768261031952897603640472973347990482573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941020492146532186089554576048169895156980515575146603280485705143030862059542125827768261031952897603640472973347990482573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P00AtanDown ^ 2)) * q11EdgeS005G035082P00AtanH1)) = q11EdgeS005G035082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P00AtanDown ^ 2) 0 5 q11EdgeS005G035082P00AtanH1 q11EdgeS005G035082P00AtanH0 q11EdgeS005G035082P00AtanH1_exact hBridge33
theorem q11EdgeS005G035082P00AtanP0_exact : (q11EdgeS005G035082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G035082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_300bdf6c89e8a214 : q11EdgeS005G035082P00AtanP1 = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanP1_exact : (q11EdgeS005G035082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G035082P00AtanP1 = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_300bdf6c89e8a214
  have hBridge2 : q11EdgeS005G035082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge10 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2628134832987602576521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P00AtanP0 * (q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2628134832987602576521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2628134832987602576521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P00AtanP0 * (q11EdgeS005G035082P00AtanDown ^ 2)) = q11EdgeS005G035082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P00AtanDown ^ 2) 0 q11EdgeS005G035082P00AtanP0 q11EdgeS005G035082P00AtanP1 q11EdgeS005G035082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4641d5db9ea75767 : q11EdgeS005G035082P00AtanP2 = N3.frac (6907092700362773688030929808094917660463441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanP2_exact : (q11EdgeS005G035082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G035082P00AtanP2 = N3.frac (6907092700362773688030929808094917660463441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4641d5db9ea75767
  have hBridge2 : q11EdgeS005G035082P00AtanP1 = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_300bdf6c89e8a214
  have hBridge3 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge10 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2628134832987602576521 : Int) * (2628134832987602576521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6907092700362773688030929808094917660463441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P00AtanP1 * (q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (6907092700362773688030929808094917660463441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6907092700362773688030929808094917660463441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6907092700362773688030929808094917660463441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P00AtanP1 * (q11EdgeS005G035082P00AtanDown ^ 2)) = q11EdgeS005G035082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P00AtanDown ^ 2) 1 q11EdgeS005G035082P00AtanP1 q11EdgeS005G035082P00AtanP2 q11EdgeS005G035082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_125a79a8b0505415 : q11EdgeS005G035082P00AtanP3 = N3.frac (18152770920497807112794854847694700403249759318675951786525468761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanP3_exact : (q11EdgeS005G035082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G035082P00AtanP3 = N3.frac (18152770920497807112794854847694700403249759318675951786525468761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_125a79a8b0505415
  have hBridge2 : q11EdgeS005G035082P00AtanP2 = N3.frac (6907092700362773688030929808094917660463441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4641d5db9ea75767
  have hBridge3 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge10 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6907092700362773688030929808094917660463441 : Int) * (2628134832987602576521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (18152770920497807112794854847694700403249759318675951786525468761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P00AtanP2 * (q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (18152770920497807112794854847694700403249759318675951786525468761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18152770920497807112794854847694700403249759318675951786525468761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (18152770920497807112794854847694700403249759318675951786525468761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P00AtanP2 * (q11EdgeS005G035082P00AtanDown ^ 2)) = q11EdgeS005G035082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P00AtanDown ^ 2) 2 q11EdgeS005G035082P00AtanP2 q11EdgeS005G035082P00AtanP3 q11EdgeS005G035082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_44fd64c84d485c2c : q11EdgeS005G035082P00AtanP4 = N3.frac (47707929571404712984832630052137175744480631616475496995517712204566509070750897560481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanP4_exact : (q11EdgeS005G035082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G035082P00AtanP4 = N3.frac (47707929571404712984832630052137175744480631616475496995517712204566509070750897560481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44fd64c84d485c2c
  have hBridge2 : q11EdgeS005G035082P00AtanP3 = N3.frac (18152770920497807112794854847694700403249759318675951786525468761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_125a79a8b0505415
  have hBridge3 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge10 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18152770920497807112794854847694700403249759318675951786525468761 : Int) * (2628134832987602576521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47707929571404712984832630052137175744480631616475496995517712204566509070750897560481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P00AtanP3 * (q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (47707929571404712984832630052137175744480631616475496995517712204566509070750897560481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47707929571404712984832630052137175744480631616475496995517712204566509070750897560481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47707929571404712984832630052137175744480631616475496995517712204566509070750897560481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P00AtanP3 * (q11EdgeS005G035082P00AtanDown ^ 2)) = q11EdgeS005G035082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P00AtanDown ^ 2) 3 q11EdgeS005G035082P00AtanP3 q11EdgeS005G035082P00AtanP4 q11EdgeS005G035082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dd5384f08b0d51b4 : q11EdgeS005G035082P00AtanP5 = N3.frac (125382871516328031529603024519254897449618569028396976857844101263610038911005637654144046685096369028066601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanP5_exact : (q11EdgeS005G035082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G035082P00AtanP5 = N3.frac (125382871516328031529603024519254897449618569028396976857844101263610038911005637654144046685096369028066601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd5384f08b0d51b4
  have hBridge2 : q11EdgeS005G035082P00AtanP4 = N3.frac (47707929571404712984832630052137175744480631616475496995517712204566509070750897560481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44fd64c84d485c2c
  have hBridge3 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge10 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47707929571404712984832630052137175744480631616475496995517712204566509070750897560481 : Int) * (2628134832987602576521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (125382871516328031529603024519254897449618569028396976857844101263610038911005637654144046685096369028066601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P00AtanP4 * (q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (125382871516328031529603024519254897449618569028396976857844101263610038911005637654144046685096369028066601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125382871516328031529603024519254897449618569028396976857844101263610038911005637654144046685096369028066601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (125382871516328031529603024519254897449618569028396976857844101263610038911005637654144046685096369028066601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P00AtanP4 * (q11EdgeS005G035082P00AtanDown ^ 2)) = q11EdgeS005G035082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P00AtanDown ^ 2) 4 q11EdgeS005G035082P00AtanP4 q11EdgeS005G035082P00AtanP5 q11EdgeS005G035082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_96e7780075aa51a3 : q11EdgeS005G035082P00AtanP6 = N3.frac (329523092092070803362071013931255922373461000473917422564727940915842802484172170713536971008925097518462302887246431710786875121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanP6_exact : (q11EdgeS005G035082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G035082P00AtanP6 = N3.frac (329523092092070803362071013931255922373461000473917422564727940915842802484172170713536971008925097518462302887246431710786875121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_96e7780075aa51a3
  have hBridge2 : q11EdgeS005G035082P00AtanP5 = N3.frac (125382871516328031529603024519254897449618569028396976857844101263610038911005637654144046685096369028066601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd5384f08b0d51b4
  have hBridge3 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51265337539 : Int) * (-51265337539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2628134832987602576521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P00AtanDown ^ 2) = (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanDown) := pow_two q11EdgeS005G035082P00AtanDown
  have hBridge10 : (q11EdgeS005G035082P00AtanDown ^ 2) = N3.frac (2628134832987602576521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125382871516328031529603024519254897449618569028396976857844101263610038911005637654144046685096369028066601 : Int) * (2628134832987602576521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (329523092092070803362071013931255922373461000473917422564727940915842802484172170713536971008925097518462302887246431710786875121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P00AtanP5 * (q11EdgeS005G035082P00AtanDown ^ 2)) = N3.frac (329523092092070803362071013931255922373461000473917422564727940915842802484172170713536971008925097518462302887246431710786875121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (329523092092070803362071013931255922373461000473917422564727940915842802484172170713536971008925097518462302887246431710786875121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (329523092092070803362071013931255922373461000473917422564727940915842802484172170713536971008925097518462302887246431710786875121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P00AtanP5 * (q11EdgeS005G035082P00AtanDown ^ 2)) = q11EdgeS005G035082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P00AtanDown ^ 2) 5 q11EdgeS005G035082P00AtanP5 q11EdgeS005G035082P00AtanP6 q11EdgeS005G035082P00AtanP5_exact hBridge19
def q11EdgeS005G035082P00AtanSeries : QI := ⟨((-554128598418551213008316008419794032622035796202942293953952752487798351434220430137900941112618302137444251595054980767184384465412780197064316385786262633367 : Rat) / (3465 * 2 ^ 520)), ((-554128598407734345276142639726111382765785301432948248736461456658552269536952850938809581718707389661464879866952075407959756254752200738817082788130135032937 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G035082P00AtanShifted : QI := ⟨((677032342063413734149033025684469510352655935455086294114874794181923138409274658462002361128117860766617952611505196006556128233600801700104967521272828577931658745823354393 : Rat) / (330448150634765625 * 2 ^ 520)), ((677032342064445311044180981639961428076069082227890798410835277016428635246799405084291094892684983377309185894123611398070219159785104988068505447170964400784297419988541927 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G035082P00AtanPositive : QI := ⟨((1104611733201746760492201220503530760918502672689949706042071055804541915075100722039447824161152505198589031490326626633485874337117363889401015474260954379483773328638074393 : Rat) / (330448150634765625 * 2 ^ 520)), ((1104611733202778337393020325687202744431713670612508025869246870983817021660405270956963109727990726475615530207899670977263876443552665000388022297124836645801303676851855847 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G035082P00AtanValue : QI := ⟨((-1070800111201 : Rat) / 1099511627776), ((-1070800111199 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cbaec2194b352c5a : q11EdgeS005G035082P00AtanSeries.lo = N3.frac (-554128598418551213008316008419794032622035796202942293953952752487798351434220430137900941112618302137444251595054980767184384465412780197064316385786262633367) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bfc766b511f56ec : q11EdgeS005G035082P00AtanSeries.hi = N3.frac (-554128598407734345276142639726111382765785301432948248736461456658552269536952850938809581718707389661464879866952075407959756254752200738817082788130135032937) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanSeries_exact : atser q11EdgeS005G035082P00AtanRatio = q11EdgeS005G035082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082P00AtanRatio q11EdgeS005G035082P00AtanDown q11EdgeS005G035082P00AtanUp q11EdgeS005G035082P00AtanH0 q11EdgeS005G035082P00AtanP6 q11EdgeS005G035082P00AtanSeries
    q11EdgeS005G035082P00AtanDown_exact q11EdgeS005G035082P00AtanUp_exact q11EdgeS005G035082P00AtanH0_exact q11EdgeS005G035082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P00AtanDown = N3.frac (-51265337539) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P00AtanUp = N3.frac (-25632668769) (549755813888) := by simp only [q11EdgeS005G035082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P00AtanH0 = N3.frac (8941020492146532186089554576048169895156980515575146603280485705143030862059542125827768261031952897603640472973347990482573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e059037783b738f
  have hBridge7 : q11EdgeS005G035082P00AtanP6 = N3.frac (329523092092070803362071013931255922373461000473917422564727940915842802484172170713536971008925097518462302887246431710786875121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_96e7780075aa51a3
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-51265337539 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-51265337539 : Int) * (8941020492146532186089554576048169895156980515575146603280485705143030862059542125827768261031952897603640472973347990482573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-458364433473007871168208575823271474398440847523006137336583424366021905416976575796350149680874125759999733082180291682996464342207847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanH0) = N3.frac (-458364433473007871168208575823271474398440847523006137336583424366021905416976575796350149680874125759999733082180291682996464342207847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G035082P00AtanDown) = N3.frac (51265337539) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-51265337539) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (51265337539 : Int) * (329523092092070803362071013931255922373461000473917422564727940915842802484172170713536971008925097518462302887246431710786875121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16893112542994991399843466559273806202668260204948015633393672966755130062014794036619803295328202505852461241761942579926802380369106467219 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G035082P00AtanDown) * q11EdgeS005G035082P00AtanP6) = N3.frac (16893112542994991399843466559273806202668260204948015633393672966755130062014794036619803295328202505852461241761942579926802380369106467219) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (16893112542994991399843466559273806202668260204948015633393672966755130062014794036619803295328202505852461241761942579926802380369106467219 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1299470195614999338449497427636446630974481554226770433337974843596548466308830310509215638102169423527112403212457121532830952336085112863 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G035082P00AtanDown) * q11EdgeS005G035082P00AtanP6) / (13 : Rat)) = N3.frac (1299470195614999338449497427636446630974481554226770433337974843596548466308830310509215638102169423527112403212457121532830952336085112863) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-458364433473007871168208575823271474398440847523006137336583424366021905416976575796350149680874125759999733082180291682996464342207847 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (1299470195614999338449497427636446630974481554226770433337974843596548466308830310509215638102169423527112403212457121532830952336085112863 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-554128598418551213008316008419794032622035796202942293953952752487798351434220430137900941112618302137444251595054980767184384465412780197064316385786262633367 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanH0) - (((-q11EdgeS005G035082P00AtanDown) * q11EdgeS005G035082P00AtanP6) / (13 : Rat))) = N3.frac (-554128598418551213008316008419794032622035796202942293953952752487798351434220430137900941112618302137444251595054980767184384465412780197064316385786262633367) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-458364433473007871168208575823271474398440847523006137336583424366021905416976575796350149680874125759999733082180291682996464342207847 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (1299470195614999338449497427636446630974481554226770433337974843596548466308830310509215638102169423527112403212457121532830952336085112863 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-554128598418551204002987552807848617167018622682367141300795581696279248402054764013820069592424250308579879547020875724295430203084927974545816696716430492777 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanH0) + (((-q11EdgeS005G035082P00AtanDown) * q11EdgeS005G035082P00AtanP6) / (13 : Rat))) = N3.frac (-554128598418551204002987552807848617167018622682367141300795581696279248402054764013820069592424250308579879547020875724295430203084927974545816696716430492777) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-25632668769 : Int) * 1099511627776 - (-51265337539 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G035082P00AtanUp - q11EdgeS005G035082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-554128598418551204002987552807848617167018622682367141300795581696279248402054764013820069592424250308579879547020875724295430203084927974545816696716430492777 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-554128598407734345276142639726111382765785301432948248736461456658552269536952850938809581718707389661464879866952075407959756254752200738817082788130135032937 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanH0) + (((-q11EdgeS005G035082P00AtanDown) * q11EdgeS005G035082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P00AtanUp - q11EdgeS005G035082P00AtanDown)) = N3.frac (-554128598407734345276142639726111382765785301432948248736461456658552269536952850938809581718707389661464879866952075407959756254752200738817082788130135032937) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G035082P00AtanSeries.lo = N3.frac (-554128598418551213008316008419794032622035796202942293953952752487798351434220430137900941112618302137444251595054980767184384465412780197064316385786262633367) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbaec2194b352c5a
  have hBridge53 : q11EdgeS005G035082P00AtanSeries.hi = N3.frac (-554128598407734345276142639726111382765785301432948248736461456658552269536952850938809581718707389661464879866952075407959756254752200738817082788130135032937) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bfc766b511f56ec
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-554128598418551213008316008419794032622035796202942293953952752487798351434220430137900941112618302137444251595054980767184384465412780197064316385786262633367 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-554128598418551213008316008419794032622035796202942293953952752487798351434220430137900941112618302137444251595054980767184384465412780197064316385786262633367 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanH0) - (((-q11EdgeS005G035082P00AtanDown) * q11EdgeS005G035082P00AtanP6) / (13 : Rat))) = q11EdgeS005G035082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-554128598407734345276142639726111382765785301432948248736461456658552269536952850938809581718707389661464879866952075407959756254752200738817082788130135032937 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-554128598407734345276142639726111382765785301432948248736461456658552269536952850938809581718707389661464879866952075407959756254752200738817082788130135032937 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G035082P00AtanDown * q11EdgeS005G035082P00AtanH0) + (((-q11EdgeS005G035082P00AtanDown) * q11EdgeS005G035082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P00AtanUp - q11EdgeS005G035082P00AtanDown)) = q11EdgeS005G035082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_43a2b5ff8264de43 : q11EdgeS005G035082P00AtanShifted.lo = N3.frac (677032342063413734149033025684469510352655935455086294114874794181923138409274658462002361128117860766617952611505196006556128233600801700104967521272828577931658745823354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4193acefd524d411 : q11EdgeS005G035082P00AtanShifted.hi = N3.frac (677032342064445311044180981639961428076069082227890798410835277016428635246799405084291094892684983377309185894123611398070219159785104988068505447170964400784297419988541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanShifted_exact : atanS q11EdgeS005G035082P00AtanReduced = q11EdgeS005G035082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082P00AtanReduced q11EdgeS005G035082P00AtanRatio q11EdgeS005G035082P00AtanIndex q11EdgeS005G035082P00AtanSeries q11EdgeS005G035082P00AtanShifted
    q11EdgeS005G035082P00AtanIndex_exact q11EdgeS005G035082P00AtanRatio_exact q11EdgeS005G035082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P00AtanSeries.lo = N3.frac (-554128598418551213008316008419794032622035796202942293953952752487798351434220430137900941112618302137444251595054980767184384465412780197064316385786262633367) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbaec2194b352c5a
  have hBridge9 : q11EdgeS005G035082P00AtanSeries.hi = N3.frac (-554128598407734345276142639726111382765785301432948248736461456658552269536952850938809581718707389661464879866952075407959756254752200738817082788130135032937) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bfc766b511f56ec
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-554128598418551213008316008419794032622035796202942293953952752487798351434220430137900941112618302137444251595054980767184384465412780197064316385786262633367 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (677032342063413734149033025684469510352655935455086294114874794181923138409274658462002361128117860766617952611505196006556128233600801700104967521272828577931658745823354393 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G035082P00AtanSeries.lo) = N3.frac (677032342063413734149033025684469510352655935455086294114874794181923138409274658462002361128117860766617952611505196006556128233600801700104967521272828577931658745823354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-554128598407734345276142639726111382765785301432948248736461456658552269536952850938809581718707389661464879866952075407959756254752200738817082788130135032937 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (677032342064445311044180981639961428076069082227890798410835277016428635246799405084291094892684983377309185894123611398070219159785104988068505447170964400784297419988541927 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G035082P00AtanSeries.hi) = N3.frac (677032342064445311044180981639961428076069082227890798410835277016428635246799405084291094892684983377309185894123611398070219159785104988068505447170964400784297419988541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G035082P00AtanShifted.lo = N3.frac (677032342063413734149033025684469510352655935455086294114874794181923138409274658462002361128117860766617952611505196006556128233600801700104967521272828577931658745823354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43a2b5ff8264de43
  have hBridge21 : q11EdgeS005G035082P00AtanShifted.hi = N3.frac (677032342064445311044180981639961428076069082227890798410835277016428635246799405084291094892684983377309185894123611398070219159785104988068505447170964400784297419988541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4193acefd524d411
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (677032342063413734149033025684469510352655935455086294114874794181923138409274658462002361128117860766617952611505196006556128233600801700104967521272828577931658745823354393 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (677032342063413734149033025684469510352655935455086294114874794181923138409274658462002361128117860766617952611505196006556128233600801700104967521272828577931658745823354393 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G035082P00AtanSeries.lo) = q11EdgeS005G035082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (677032342064445311044180981639961428076069082227890798410835277016428635246799405084291094892684983377309185894123611398070219159785104988068505447170964400784297419988541927 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (677032342064445311044180981639961428076069082227890798410835277016428635246799405084291094892684983377309185894123611398070219159785104988068505447170964400784297419988541927 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G035082P00AtanSeries.hi) = q11EdgeS005G035082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G035082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_67730756a80481c2 : q11EdgeS005G035082P00AtanPositive.lo = N3.frac (1104611733201746760492201220503530760918502672689949706042071055804541915075100722039447824161152505198589031490326626633485874337117363889401015474260954379483773328638074393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2581b4890a52edc1 : q11EdgeS005G035082P00AtanPositive.hi = N3.frac (1104611733202778337393020325687202744431713670612508025869246870983817021660405270956963109727990726475615530207899670977263876443552665000388022297124836645801303676851855847) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P00AtanPositive_exact : atanP q11EdgeS005G035082P00AtanMagnitude = q11EdgeS005G035082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082P00AtanMagnitude q11EdgeS005G035082P00AtanReduced q11EdgeS005G035082P00AtanShifted q11EdgeS005G035082P00AtanPositive
    q11EdgeS005G035082P00AtanReduced_exact q11EdgeS005G035082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P00AtanMagnitude = N3.frac (94951747153234250481) (64530070013750000000) := by simp only [q11EdgeS005G035082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 64530070013750000000 < (94951747153234250481 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082P00AtanShifted.lo = N3.frac (677032342063413734149033025684469510352655935455086294114874794181923138409274658462002361128117860766617952611505196006556128233600801700104967521272828577931658745823354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43a2b5ff8264de43
  have hBridge24 : q11EdgeS005G035082P00AtanShifted.hi = N3.frac (677032342064445311044180981639961428076069082227890798410835277016428635246799405084291094892684983377309185894123611398070219159785104988068505447170964400784297419988541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4193acefd524d411
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (677032342064445311044180981639961428076069082227890798410835277016428635246799405084291094892684983377309185894123611398070219159785104988068505447170964400784297419988541927 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1104611733201746760492201220503530760918502672689949706042071055804541915075100722039447824161152505198589031490326626633485874337117363889401015474260954379483773328638074393 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P00AtanShifted.hi) = N3.frac (1104611733201746760492201220503530760918502672689949706042071055804541915075100722039447824161152505198589031490326626633485874337117363889401015474260954379483773328638074393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (677032342063413734149033025684469510352655935455086294114874794181923138409274658462002361128117860766617952611505196006556128233600801700104967521272828577931658745823354393 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1104611733202778337393020325687202744431713670612508025869246870983817021660405270956963109727990726475615530207899670977263876443552665000388022297124836645801303676851855847 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P00AtanShifted.lo) = N3.frac (1104611733202778337393020325687202744431713670612508025869246870983817021660405270956963109727990726475615530207899670977263876443552665000388022297124836645801303676851855847) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082P00AtanPositive.lo = N3.frac (1104611733201746760492201220503530760918502672689949706042071055804541915075100722039447824161152505198589031490326626633485874337117363889401015474260954379483773328638074393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67730756a80481c2
  have hBridge46 : q11EdgeS005G035082P00AtanPositive.hi = N3.frac (1104611733202778337393020325687202744431713670612508025869246870983817021660405270956963109727990726475615530207899670977263876443552665000388022297124836645801303676851855847) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2581b4890a52edc1
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1104611733201746760492201220503530760918502672689949706042071055804541915075100722039447824161152505198589031490326626633485874337117363889401015474260954379483773328638074393 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1104611733201746760492201220503530760918502672689949706042071055804541915075100722039447824161152505198589031490326626633485874337117363889401015474260954379483773328638074393 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P00AtanShifted.hi) = q11EdgeS005G035082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1104611733202778337393020325687202744431713670612508025869246870983817021660405270956963109727990726475615530207899670977263876443552665000388022297124836645801303676851855847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1104611733202778337393020325687202744431713670612508025869246870983817021660405270956963109727990726475615530207899670977263876443552665000388022297124836645801303676851855847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P00AtanShifted.lo) = q11EdgeS005G035082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082P00AtanValue_exact : atanI q11EdgeS005G035082P00AtanArgument = q11EdgeS005G035082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082P00AtanArgument q11EdgeS005G035082P00AtanMagnitude q11EdgeS005G035082P00AtanPositive q11EdgeS005G035082P00AtanValue
    q11EdgeS005G035082P00AtanMagnitude_exact q11EdgeS005G035082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P00AtanArgument = N3.frac (-94951747153234250481) (64530070013750000000) := by simp only [q11EdgeS005G035082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-94951747153234250481 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G035082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P00AtanPositive.lo = N3.frac (1104611733201746760492201220503530760918502672689949706042071055804541915075100722039447824161152505198589031490326626633485874337117363889401015474260954379483773328638074393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67730756a80481c2
  have hBridge10 : q11EdgeS005G035082P00AtanPositive.hi = N3.frac (1104611733202778337393020325687202744431713670612508025869246870983817021660405270956963109727990726475615530207899670977263876443552665000388022297124836645801303676851855847) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2581b4890a52edc1
  have hBridge11 : (-q11EdgeS005G035082P00AtanPositive.hi) = N3.frac (-1104611733202778337393020325687202744431713670612508025869246870983817021660405270956963109727990726475615530207899670977263876443552665000388022297124836645801303676851855847) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1104611733202778337393020325687202744431713670612508025869246870983817021660405270956963109727990726475615530207899670977263876443552665000388022297124836645801303676851855847) (((330448150634765625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : (-1070800111201 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (-1104611733202778337393020325687202744431713670612508025869246870983817021660405270956963109727990726475615530207899670977263876443552665000388022297124836645801303676851855847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 280518480696273936056319577635734238783443260237227663466024232367433494308158560847678637741231311958057866641653105602888155075794794605571217635412222401722086458526793728 rfl
  have hInt14 : (-1104611733202778337393020325687202744431713670612508025869246870983817021660405270956963109727990726475615530207899670977263876443552665000388022297124836645801303676851855847 : Int) * 1099511627776 < ((-1070800111201 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 853711364939739221903250652315028867459623208716694286089936226677876866146061172419374449249694478494724369408546459001805624317354494087407117174306561598277913541473206271 rfl
  have hBridge15 : (rdn (-q11EdgeS005G035082P00AtanPositive.hi)) = N3.frac (-1070800111201) 1099511627776 := root129_rdn_cert (-1070800111201 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G035082P00AtanPositive.lo) = N3.frac (-1104611733201746760492201220503530760918502672689949706042071055804541915075100722039447824161152505198589031490326626633485874337117363889401015474260954379483773328638074393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1104611733201746760492201220503530760918502672689949706042071055804541915075100722039447824161152505198589031490326626633485874337117363889401015474260954379483773328638074393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((-1070800111199 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (-1104611733201746760492201220503530760918502672689949706042071055804541915075100722039447824161152505198589031490326626633485874337117363889401015474260954379483773328638074393 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 280519432455996426315691397142230658917829414753001262614565474646224714848589218536397072706188559549990113198634374626029105052670615705678167543301168850537026982386860031 rfl
  have hInt19 : (-1104611733201746760492201220503530760918502672689949706042071055804541915075100722039447824161152505198589031490326626633485874337117363889401015474260954379483773328638074393 : Int) * 1099511627776 ≤ (-1070800111199 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 853710413180016731643878832808532447325237054200920686941394984399085645605630514730656014284737230902792122851565189978664674340478672987300167266417615149462973017613139968 rfl
  have hBridge20 : (rup (-q11EdgeS005G035082P00AtanPositive.lo)) = N3.frac (-1070800111199) 1099511627776 := root129_rup_cert (-1070800111199 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P00AtanValue.lo = N3.frac (-1070800111201) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G035082P00AtanValue.hi = N3.frac (-1070800111199) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1070800111201 : Int) * 1099511627776 = (-1070800111201 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G035082P00AtanPositive.hi)) = q11EdgeS005G035082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1070800111199 : Int) * 1099511627776 = (-1070800111199 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G035082P00AtanPositive.lo)) = q11EdgeS005G035082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G035082P00 : EV := ⟨⟨((464668238635 : Rat) / 1099511627776), ((464668238637 : Rat) / 1099511627776)⟩, ⟨((-1773999350785 : Rat) / 2199023255552), ((-443499837695 : Rat) / 549755813888)⟩, ⟨((-1070800111201 : Rat) / 1099511627776), ((-1070800111199 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G035082P00AtU_exact : edge q11EdgeS005G035082P00U q11EdgeS005G035082Y = q11EdgeS005G035082P00 := by
  refine q11Edge082_exact q11EdgeS005G035082P00U q11EdgeS005G035082Y q11EdgeS005G035082P00LogArgument q11EdgeS005G035082P00AtanArgument q11EdgeS005G035082P00LogValue q11EdgeS005G035082P00AtanValue q11EdgeS005G035082P00
    q11EdgeS005G035082P00LogArgument_exact q11EdgeS005G035082P00AtanArgument_exact q11EdgeS005G035082P00LogValue_exact q11EdgeS005G035082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P00U = N3.frac (-94951747153234250481) (257224193286442405000) := by simp only [q11EdgeS005G035082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-94951747153234250481 : Int) * 1 < (0 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G035082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082P00LogValue.lo = N3.frac (-1773999350785) (1099511627776) := by simp only [q11EdgeS005G035082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082P00LogValue.hi = N3.frac (-443499837695) (274877906944) := by simp only [q11EdgeS005G035082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1773999350785 : Int) * (2199023255552 : Int) = (-1773999350785 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.lo) = N3.frac (-1773999350785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-443499837695 : Int) * (549755813888 : Int) = (-443499837695 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.hi) = N3.frac (-443499837695) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082P00AtanValue.lo = N3.frac (-1070800111201) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082P00AtanValue.hi = N3.frac (-1070800111199) (1099511627776) := by simp only [q11EdgeS005G035082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-443499837695 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-993255651583 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.hi) - (1 : Rat)) = N3.frac (-993255651583) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-94951747153234250481 : Int) * (-993255651583 : Int) * (141410495731872369876811120640000 : Int) = (94311359487629950807338286161423 : Int) * 257224193286442405000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.hi) - (1 : Rat))) = N3.frac (94311359487629950807338286161423) (141410495731872369876811120640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (-1070800111201 : Int) * (3535262393296809246920278016 : Int) = (-863735076831647694987671875 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082P00AtanValue.lo) = N3.frac (-863735076831647694987671875) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((94311359487629950807338286161423 : Int) * 3535262393296809246920278016 + (-863735076831647694987671875 : Int) * 141410495731872369876811120640000) * (141410495731872369876811120640000 : Int) = (59761956414364043007831411161423 : Int) * 141410495731872369876811120640000 * 3535262393296809246920278016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P00AtanValue.lo)) = N3.frac (59761956414364043007831411161423) (141410495731872369876811120640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1773999350785 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3973022606337 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.lo) - (1 : Rat)) = N3.frac (-3973022606337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-94951747153234250481 : Int) * (-3973022606337 : Int) * (565641982927489479507244482560000 : Int) = (377245437950994561965119315898097 : Int) * 257224193286442405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.lo) - (1 : Rat))) = N3.frac (377245437950994561965119315898097) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (-1070800111199 : Int) * (3535262393296809246920278016 : Int) = (-863735076830034443237328125 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082P00AtanValue.hi) = N3.frac (-863735076830034443237328125) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((377245437950994561965119315898097 : Int) * 3535262393296809246920278016 + (-863735076830034443237328125 : Int) * 565641982927489479507244482560000) * (565641982927489479507244482560000 : Int) = (239047825658189051047146815898097 : Int) * 565641982927489479507244482560000 * 3535262393296809246920278016 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P00AtanValue.hi)) = N3.frac (239047825658189051047146815898097) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (141410495731872369876811120640000 : Nat) := by decide +kernel
  have hInt79 : (464668238635 : Int) * 141410495731872369876811120640000 ≤ (59761956414364043007831411161423 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (59761956414364043007831411161423 : Int) * 1099511627776 < ((464668238635 : Int)+1) * 141410495731872369876811120640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P00AtanValue.lo))) = N3.frac (464668238635) 1099511627776 := root129_rdn_cert (464668238635 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (565641982927489479507244482560000 : Nat) := by decide +kernel
  have hInt83 : ((464668238637 : Int)-1) * 565641982927489479507244482560000 < (239047825658189051047146815898097 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (239047825658189051047146815898097 : Int) * 1099511627776 ≤ (464668238637 : Int) * 565641982927489479507244482560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P00AtanValue.hi))) = N3.frac (464668238637) 1099511627776 := root129_rup_cert (464668238637 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082P00.g.lo = N3.frac (464668238635) (1099511627776) := by simp only [q11EdgeS005G035082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (464668238635 : Int) * 1099511627776 = (464668238635 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P00AtanValue.lo))) = q11EdgeS005G035082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082P00.g.hi = N3.frac (464668238637) (1099511627776) := by simp only [q11EdgeS005G035082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (464668238637 : Int) * 1099511627776 = (464668238637 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P00AtanValue.hi))) = q11EdgeS005G035082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082P00.l.lo = N3.frac (-1773999350785) (2199023255552) := by simp only [q11EdgeS005G035082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1773999350785 : Int) * 2199023255552 = (-1773999350785 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.lo) = q11EdgeS005G035082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082P00.l.hi = N3.frac (-443499837695) (549755813888) := by simp only [q11EdgeS005G035082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-443499837695 : Int) * 549755813888 = (-443499837695 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P00LogValue.hi) = q11EdgeS005G035082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082P00.a.lo = N3.frac (-1070800111201) (1099511627776) := by simp only [q11EdgeS005G035082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1070800111201 : Int) * 1099511627776 = (-1070800111201 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082P00AtanValue.lo = q11EdgeS005G035082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082P00.a.hi = N3.frac (-1070800111199) (1099511627776) := by simp only [q11EdgeS005G035082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1070800111199 : Int) * 1099511627776 = (-1070800111199 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082P00AtanValue.hi = q11EdgeS005G035082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082P00_exact : edge (q11EdgeS005G035082X - pinnedEdge 0) q11EdgeS005G035082Y = q11EdgeS005G035082P00 := by
  rw [q11EdgeS005G035082P00U_exact]
  exact q11EdgeS005G035082P00AtU_exact

end Li2Lean.P0.Q11Data
end
