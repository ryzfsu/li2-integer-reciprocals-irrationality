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

def q11EdgeS005G035082F03U : Rat := ((869638977670924768269 : Rat) / 257224193286442405000)
def q11EdgeS005G035082F03LogArgument : Rat := ((760436081420510664618159548802811349256361 : Rat) / 66164285611861082016257581382184025000000)
def q11EdgeS005G035082F03AtanArgument : Rat := ((869638977670924768269 : Rat) / 64530070013750000000)
theorem q11EdgeS005G035082F03U_exact : q11EdgeS005G035082X + frequencyEdge 3 = q11EdgeS005G035082F03U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 2 + (7 : Int) * 257224193286442405000) * (257224193286442405000 : Int) = (869638977670924768269 : Int) * 257224193286442405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X + frequencyEdge 3) = N3.frac (869638977670924768269) (257224193286442405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082F03U = N3.frac (869638977670924768269) (257224193286442405000) := by simp only [q11EdgeS005G035082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (869638977670924768269 : Int) * 257224193286442405000 = (869638977670924768269 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X + frequencyEdge 3) = q11EdgeS005G035082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082F03LogArgument_exact : q11EdgeS005G035082F03U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082F03LogArgument := by
  have hBridge1 : q11EdgeS005G035082F03U = N3.frac (869638977670924768269) (257224193286442405000) := by simp only [q11EdgeS005G035082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (869638977670924768269 : Int) * (869638977670924768269 : Int) * (66164285611861082016257581382184025000000 : Int) = (756271951484531187692970486302811349256361 : Int) * 257224193286442405000 * 257224193286442405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F03U * q11EdgeS005G035082F03U) = N3.frac (756271951484531187692970486302811349256361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03U ^ 2) = (q11EdgeS005G035082F03U * q11EdgeS005G035082F03U) := pow_two q11EdgeS005G035082F03U
  have hBridge8 : (q11EdgeS005G035082F03U ^ 2) = N3.frac (756271951484531187692970486302811349256361) (66164285611861082016257581382184025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((756271951484531187692970486302811349256361 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 66164285611861082016257581382184025000000) * (66164285611861082016257581382184025000000 : Int) = (760436081420510664618159548802811349256361 : Int) * 66164285611861082016257581382184025000000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082F03U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (760436081420510664618159548802811349256361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082F03LogArgument = N3.frac (760436081420510664618159548802811349256361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (760436081420510664618159548802811349256361 : Int) * 66164285611861082016257581382184025000000 = (760436081420510664618159548802811349256361 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082F03U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082F03AtanArgument_exact : q11EdgeS005G035082F03U / q11EdgeS005G035082Y = q11EdgeS005G035082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G035082F03U = N3.frac (869638977670924768269) (257224193286442405000) := by simp only [q11EdgeS005G035082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (869638977670924768269 : Int) * 51444838657288481 * (64530070013750000000 : Int) = (869638977670924768269 : Int) * 257224193286442405000 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F03U / q11EdgeS005G035082Y) = N3.frac (869638977670924768269) (64530070013750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082F03AtanArgument = N3.frac (869638977670924768269) (64530070013750000000) := by simp only [q11EdgeS005G035082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (869638977670924768269 : Int) * 64530070013750000000 = (869638977670924768269 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082F03U / q11EdgeS005G035082Y) = q11EdgeS005G035082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082F03LogK : Int := 4
def q11EdgeS005G035082F03LogDown : Rat := ((789803277147 : Rat) / 1099511627776)
def q11EdgeS005G035082F03LogUp : Rat := ((197450819287 : Rat) / 274877906944)
def q11EdgeS005G035082F03LogY : Rat := ((-309708350629 : Rat) / 1889314904923)
theorem q11EdgeS005G035082F03LogK_exact : logRed q11EdgeS005G035082F03LogArgument = q11EdgeS005G035082F03LogK := by
  have hBridge1 : q11EdgeS005G035082F03LogArgument = N3.frac (760436081420510664618159548802811349256361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66164285611861082016257581382184025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (24075706011634245852156126527373115297241 : Int) * 760436081420510664618159548802811349256361 + (-276705708640453428439296170096778479382673 : Int) * 66164285611861082016257581382184025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082F03LogArgument.num = (760436081420510664618159548802811349256361 : Int) ∧ q11EdgeS005G035082F03LogArgument.den = (66164285611861082016257581382184025000000 : Nat) := N3.canonical hInt2 (24075706011634245852156126527373115297241) (-276705708640453428439296170096778479382673) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 760436081420510664618159548802811349256361 := by decide +kernel
  have hInt6 : (760436081420510664618159548802811349256361 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 760436081420510664618159548802811349256361 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 66164285611861082016257581382184025000000 := by decide +kernel
  have hInt9 : (66164285611861082016257581382184025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 66164285611861082016257581382184025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1058628569789777312260121302114944400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (760436081420510664618159548802811349256361 : Int) * 1 * (1058628569789777312260121302114944400000000 : Int) = (760436081420510664618159548802811349256361 : Int) * 66164285611861082016257581382184025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F03LogArgument / pow2z (4 : Int)) = N3.frac (760436081420510664618159548802811349256361) (1058628569789777312260121302114944400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1058628569789777312260121302114944400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (760436081420510664618159548802811349256361 : Int) * 3 ≤ (4 : Int) * 1058628569789777312260121302114944400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G035082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1058628569789777312260121302114944400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1058628569789777312260121302114944400000000 ≤ (760436081420510664618159548802811349256361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 135 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 760436081420510664618159548802811349256361 : Int) - (Nat.log2 66164285611861082016257581382184025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G035082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G035082F03LogDown_exact : rdn (q11EdgeS005G035082F03LogArgument / pow2z q11EdgeS005G035082F03LogK) = q11EdgeS005G035082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G035082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G035082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F03LogArgument = N3.frac (760436081420510664618159548802811349256361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1058628569789777312260121302114944400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (760436081420510664618159548802811349256361 : Int) * 1 * (1058628569789777312260121302114944400000000 : Int) = (760436081420510664618159548802811349256361 : Int) * 66164285611861082016257581382184025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F03LogArgument / pow2z q11EdgeS005G035082F03LogK) = N3.frac (760436081420510664618159548802811349256361) (1058628569789777312260121302114944400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1058628569789777312260121302114944400000000 : Nat) := by decide +kernel
  have hInt17 : (789803277147 : Int) * 1058628569789777312260121302114944400000000 ≤ (760436081420510664618159548802811349256361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (760436081420510664618159548802811349256361 : Int) * 1099511627776 < ((789803277147 : Int)+1) * 1058628569789777312260121302114944400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G035082F03LogArgument / pow2z q11EdgeS005G035082F03LogK)) = N3.frac (789803277147) 1099511627776 := root129_rdn_cert (789803277147 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082F03LogDown = N3.frac (789803277147) (1099511627776) := by simp only [q11EdgeS005G035082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (789803277147 : Int) * 1099511627776 = (789803277147 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G035082F03LogArgument / pow2z q11EdgeS005G035082F03LogK)) = q11EdgeS005G035082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082F03LogUp_exact : rup (q11EdgeS005G035082F03LogArgument / pow2z q11EdgeS005G035082F03LogK) = q11EdgeS005G035082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G035082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G035082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F03LogArgument = N3.frac (760436081420510664618159548802811349256361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1058628569789777312260121302114944400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (760436081420510664618159548802811349256361 : Int) * 1 * (1058628569789777312260121302114944400000000 : Int) = (760436081420510664618159548802811349256361 : Int) * 66164285611861082016257581382184025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F03LogArgument / pow2z q11EdgeS005G035082F03LogK) = N3.frac (760436081420510664618159548802811349256361) (1058628569789777312260121302114944400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1058628569789777312260121302114944400000000 : Nat) := by decide +kernel
  have hInt17 : ((789803277148 : Int)-1) * 1058628569789777312260121302114944400000000 < (760436081420510664618159548802811349256361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (760436081420510664618159548802811349256361 : Int) * 1099511627776 ≤ (789803277148 : Int) * 1058628569789777312260121302114944400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G035082F03LogArgument / pow2z q11EdgeS005G035082F03LogK)) = N3.frac (789803277148) 1099511627776 := root129_rup_cert (789803277148 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082F03LogUp = N3.frac (197450819287) (274877906944) := by simp only [q11EdgeS005G035082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (789803277148 : Int) * 274877906944 = (197450819287 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G035082F03LogArgument / pow2z q11EdgeS005G035082F03LogK)) = q11EdgeS005G035082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082F03LogY_exact : logCoordinate q11EdgeS005G035082F03LogDown = q11EdgeS005G035082F03LogY := by
  have hBridge1 : q11EdgeS005G035082F03LogDown = N3.frac (789803277147) (1099511627776) := by simp only [q11EdgeS005G035082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((789803277147 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-309708350629 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082F03LogDown - (1 : Rat)) = N3.frac (-309708350629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((789803277147 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1889314904923 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082F03LogDown + (1 : Rat)) = N3.frac (1889314904923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-309708350629 : Int) * 1099511627776 * (1889314904923 : Int) = (-309708350629 : Int) * 1099511627776 * (1889314904923 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082F03LogDown - (1 : Rat)) / (q11EdgeS005G035082F03LogDown + (1 : Rat))) = N3.frac (-309708350629) (1889314904923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082F03LogDown = ((q11EdgeS005G035082F03LogDown - (1 : Rat)) / (q11EdgeS005G035082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082F03LogDown = N3.frac (-309708350629) (1889314904923) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-309708350629 : Int) * 1889314904923 = (-309708350629 : Int) * 1889314904923 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082F03LogDown = q11EdgeS005G035082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082F03LogH0 : Rat := ((2026202747731612927031568812733722719889613137475211838033299841425274518704187636730342157603512070726248282261654199768183052 : Rat) / 2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785)
def q11EdgeS005G035082F03LogH1 : Rat := ((190589155001278980509364325567493463298589070441871552732724667023561520123094278760322853358223123587 : Rat) / 562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665)
def q11EdgeS005G035082F03LogH2 : Rat := ((32135934289013772464532219199156179480305584659404987857261330901476749830752 : Rat) / 157590249646592445241100813362367878845678075242841552143709838307167754858385)
def q11EdgeS005G035082F03LogH3 : Rat := ((1288342599635081452151162996773610719819615791849215 : Rat) / 8829795343758758843979657658610110604077756371277413)
def q11EdgeS005G035082F03LogH4 : Rat := ((40127892271650270268255988 : Rat) / 353381570186456248433956971)
def q11EdgeS005G035082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082F03LogP1 : Rat := ((95919262449335604695641 : Rat) / 3569510809964204529635929)
def q11EdgeS005G035082F03LogP2 : Rat := ((9200504908824523387361724321081354288244400881 : Rat) / 12741407422451311463174109175483565085249287693041)
def q11EdgeS005G035082F03LogP3 : Rat := ((882505645015940007529357305477481183291215738825312169910890397259721 : Rat) / 45480591528598108294689989426368796203658896173980245928920588256036870089)
def q11EdgeS005G035082F03LogP4 : Rat := ((84649290577304151409044498391210388086446305983362309982733714795678806665380387246633576161 : Rat) / 162343463104897372537244230690281548534879410851798428658849408748784194376361794500871703839827681)
def q11EdgeS005G035082F03LogP5 : Rat := ((8119497519034508321301795122421985649816193799808037743605562913219015911962904971140027550515786057618363798214201 : Rat) / 579486746479956174589918401351294908379437622308150485477371459603563666217923828683008263524384882932357311350925026350649)
def q11EdgeS005G035082F03LogP6 : Rat := ((778816213485000318252254734451769096861398670522807171476377408400603984012522305809934920120735943013114078175301305509670338665928997841 : Rat) / 2068484205791190012864965854514813472081217755897224112403412469390657479928783242464063326574087030188443206794617548176367501061863508971462867921)
theorem q11EdgeS005G035082F03LogH6_exact : hsum (q11EdgeS005G035082F03LogY ^ 2) 6 0 = q11EdgeS005G035082F03LogH6 := by
  have hBridge1 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge8 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082F03LogH5_exact : hsum (q11EdgeS005G035082F03LogY ^ 2) 5 1 = q11EdgeS005G035082F03LogH5 := by
  have hBridge1 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge8 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95919262449335604695641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3569510809964204529635929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH6)) = q11EdgeS005G035082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F03LogY ^ 2) 5 0 q11EdgeS005G035082F03LogH6 q11EdgeS005G035082F03LogH5 q11EdgeS005G035082F03LogH6_exact hBridge32
theorem q11EdgeS005G035082F03LogH4_exact : hsum (q11EdgeS005G035082F03LogY ^ 2) 4 2 = q11EdgeS005G035082F03LogH4 := by
  have hBridge1 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge8 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F03LogH4 = N3.frac (40127892271650270268255988) (353381570186456248433956971) := by simp only [q11EdgeS005G035082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39264618909606249825995219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95919262449335604695641 : Int) * (1 : Int) * (39264618909606249825995219 : Int) = (95919262449335604695641 : Int) * 3569510809964204529635929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH5) = N3.frac (95919262449335604695641) (39264618909606249825995219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39264618909606249825995219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (353381570186456248433956971 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39264618909606249825995219 + (95919262449335604695641 : Int) * 9) * (353381570186456248433956971 : Int) = (40127892271650270268255988 : Int) * 9 * 39264618909606249825995219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH5)) = N3.frac (40127892271650270268255988) (353381570186456248433956971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353381570186456248433956971 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (353381570186456248433956971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40127892271650270268255988 : Int) * 353381570186456248433956971 = (40127892271650270268255988 : Int) * 353381570186456248433956971 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH5)) = q11EdgeS005G035082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F03LogY ^ 2) 4 1 q11EdgeS005G035082F03LogH5 q11EdgeS005G035082F03LogH4 q11EdgeS005G035082F03LogH5_exact hBridge32
theorem q11EdgeS005G035082F03LogH3_exact : hsum (q11EdgeS005G035082F03LogY ^ 2) 3 3 = q11EdgeS005G035082F03LogH3 := by
  have hBridge1 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge8 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F03LogH3 = N3.frac (1288342599635081452151162996773610719819615791849215) (8829795343758758843979657658610110604077756371277413) := by simp only [q11EdgeS005G035082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F03LogH4 = N3.frac (40127892271650270268255988) (353381570186456248433956971) := by simp only [q11EdgeS005G035082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (353381570186456248433956971 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1261399334822679834854236808372872943439679481611059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95919262449335604695641 : Int) * (40127892271650270268255988 : Int) * (1261399334822679834854236808372872943439679481611059 : Int) = (3849037830343088185275169771533968054276615748308 : Int) * 3569510809964204529635929 * 353381570186456248433956971 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH4) = N3.frac (3849037830343088185275169771533968054276615748308) (1261399334822679834854236808372872943439679481611059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1261399334822679834854236808372872943439679481611059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8829795343758758843979657658610110604077756371277413 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1261399334822679834854236808372872943439679481611059 + (3849037830343088185275169771533968054276615748308 : Int) * 7) * (8829795343758758843979657658610110604077756371277413 : Int) = (1288342599635081452151162996773610719819615791849215 : Int) * 7 * 1261399334822679834854236808372872943439679481611059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH4)) = N3.frac (1288342599635081452151162996773610719819615791849215) (8829795343758758843979657658610110604077756371277413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8829795343758758843979657658610110604077756371277413 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8829795343758758843979657658610110604077756371277413 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1288342599635081452151162996773610719819615791849215 : Int) * 8829795343758758843979657658610110604077756371277413 = (1288342599635081452151162996773610719819615791849215 : Int) * 8829795343758758843979657658610110604077756371277413 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH4)) = q11EdgeS005G035082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F03LogY ^ 2) 3 2 q11EdgeS005G035082F03LogH4 q11EdgeS005G035082F03LogH3 q11EdgeS005G035082F03LogH4_exact hBridge32
theorem q11EdgeS005G035082F03LogH2_exact : hsum (q11EdgeS005G035082F03LogY ^ 2) 2 4 = q11EdgeS005G035082F03LogH2 := by
  have hBridge1 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge8 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F03LogH2 = N3.frac (32135934289013772464532219199156179480305584659404987857261330901476749830752) (157590249646592445241100813362367878845678075242841552143709838307167754858385) := by simp only [q11EdgeS005G035082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F03LogH3 = N3.frac (1288342599635081452151162996773610719819615791849215) (8829795343758758843979657658610110604077756371277413) := by simp only [q11EdgeS005G035082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8829795343758758843979657658610110604077756371277413 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31518049929318489048220162672473575769135615048568310428741967661433550971677 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95919262449335604695641 : Int) * (1288342599635081452151162996773610719819615791849215 : Int) * (31518049929318489048220162672473575769135615048568310428741967661433550971677 : Int) = (123576871939056683262411305336520742233993922167335485703872648008639771815 : Int) * 3569510809964204529635929 * 8829795343758758843979657658610110604077756371277413 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH3) = N3.frac (123576871939056683262411305336520742233993922167335485703872648008639771815) (31518049929318489048220162672473575769135615048568310428741967661433550971677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31518049929318489048220162672473575769135615048568310428741967661433550971677 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (157590249646592445241100813362367878845678075242841552143709838307167754858385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31518049929318489048220162672473575769135615048568310428741967661433550971677 + (123576871939056683262411305336520742233993922167335485703872648008639771815 : Int) * 5) * (157590249646592445241100813362367878845678075242841552143709838307167754858385 : Int) = (32135934289013772464532219199156179480305584659404987857261330901476749830752 : Int) * 5 * 31518049929318489048220162672473575769135615048568310428741967661433550971677 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH3)) = N3.frac (32135934289013772464532219199156179480305584659404987857261330901476749830752) (157590249646592445241100813362367878845678075242841552143709838307167754858385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157590249646592445241100813362367878845678075242841552143709838307167754858385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (157590249646592445241100813362367878845678075242841552143709838307167754858385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (32135934289013772464532219199156179480305584659404987857261330901476749830752 : Int) * 157590249646592445241100813362367878845678075242841552143709838307167754858385 = (32135934289013772464532219199156179480305584659404987857261330901476749830752 : Int) * 157590249646592445241100813362367878845678075242841552143709838307167754858385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH3)) = q11EdgeS005G035082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F03LogY ^ 2) 2 3 q11EdgeS005G035082F03LogH3 q11EdgeS005G035082F03LogH2 q11EdgeS005G035082F03LogH3_exact hBridge32
theorem q11EdgeS005G035082F03LogH1_exact : hsum (q11EdgeS005G035082F03LogY ^ 2) 1 5 = q11EdgeS005G035082F03LogH1 := by
  have hBridge1 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge8 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F03LogH1 = N3.frac (190589155001278980509364325567493463298589070441871552732724667023561520123094278760322853358223123587) (562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665) := by simp only [q11EdgeS005G035082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F03LogH2 = N3.frac (32135934289013772464532219199156179480305584659404987857261330901476749830752) (157590249646592445241100813362367878845678075242841552143709838307167754858385) := by simp only [q11EdgeS005G035082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (157590249646592445241100813362367878845678075242841552143709838307167754858385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95919262449335604695641 : Int) * (32135934289013772464532219199156179480305584659404987857261330901476749830752 : Int) * (562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 : Int) = (3082455115122515228847239120218274740803350908044367631753599918715775618396406111816035423222152032 : Int) * 3569510809964204529635929 * 157590249646592445241100813362367878845678075242841552143709838307167754858385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH2) = N3.frac (3082455115122515228847239120218274740803350908044367631753599918715775618396406111816035423222152032) (562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 + (3082455115122515228847239120218274740803350908044367631753599918715775618396406111816035423222152032 : Int) * 3) * (562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 : Int) = (190589155001278980509364325567493463298589070441871552732724667023561520123094278760322853358223123587 : Int) * 3 * 562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH2)) = N3.frac (190589155001278980509364325567493463298589070441871552732724667023561520123094278760322853358223123587) (562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (190589155001278980509364325567493463298589070441871552732724667023561520123094278760322853358223123587 : Int) * 562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 = (190589155001278980509364325567493463298589070441871552732724667023561520123094278760322853358223123587 : Int) * 562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH2)) = q11EdgeS005G035082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F03LogY ^ 2) 1 4 q11EdgeS005G035082F03LogH2 q11EdgeS005G035082F03LogH1 q11EdgeS005G035082F03LogH2_exact hBridge32
theorem q11EdgeS005G035082F03LogH0_exact : hsum (q11EdgeS005G035082F03LogY ^ 2) 0 6 = q11EdgeS005G035082F03LogH0 := by
  have hBridge1 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge8 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F03LogH0 = N3.frac (2026202747731612927031568812733722719889613137475211838033299841425274518704187636730342157603512070726248282261654199768183052) (2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785) := by simp only [q11EdgeS005G035082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F03LogH1 = N3.frac (190589155001278980509364325567493463298589070441871552732724667023561520123094278760322853358223123587) (562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665) := by simp only [q11EdgeS005G035082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95919262449335604695641 : Int) * (190589155001278980509364325567493463298589070441871552732724667023561520123094278760322853358223123587 : Int) * (2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 : Int) = (18281171178564782077501552051485862354861776177470405854207733898926415259081570343718524491518451365630198430698983463184267 : Int) * 3569510809964204529635929 * 562520099658469395841551259341825565673357158601481555302913201314537233514093617945520453805002914665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH1) = N3.frac (18281171178564782077501552051485862354861776177470405854207733898926415259081570343718524491518451365630198430698983463184267) (2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 + (18281171178564782077501552051485862354861776177470405854207733898926415259081570343718524491518451365630198430698983463184267 : Int) * 1) * (2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 : Int) = (2026202747731612927031568812733722719889613137475211838033299841425274518704187636730342157603512070726248282261654199768183052 : Int) * 1 * 2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH1)) = N3.frac (2026202747731612927031568812733722719889613137475211838033299841425274518704187636730342157603512070726248282261654199768183052) (2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2026202747731612927031568812733722719889613137475211838033299841425274518704187636730342157603512070726248282261654199768183052 : Int) * 2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 = (2026202747731612927031568812733722719889613137475211838033299841425274518704187636730342157603512070726248282261654199768183052 : Int) * 2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082F03LogY ^ 2) * q11EdgeS005G035082F03LogH1)) = q11EdgeS005G035082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F03LogY ^ 2) 0 5 q11EdgeS005G035082F03LogH1 q11EdgeS005G035082F03LogH0 q11EdgeS005G035082F03LogH1_exact hBridge32
theorem q11EdgeS005G035082F03LogP0_exact : (q11EdgeS005G035082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082F03LogP0 := by
  have hBridge1 : q11EdgeS005G035082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082F03LogP1_exact : (q11EdgeS005G035082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082F03LogP1 := by
  have hBridge1 : q11EdgeS005G035082F03LogP1 = N3.frac (95919262449335604695641) (3569510809964204529635929) := by simp only [q11EdgeS005G035082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge10 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (95919262449335604695641 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1 * 3569510809964204529635929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F03LogP0 * (q11EdgeS005G035082F03LogY ^ 2)) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (95919262449335604695641 : Int) * 3569510809964204529635929 = (95919262449335604695641 : Int) * 3569510809964204529635929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F03LogP0 * (q11EdgeS005G035082F03LogY ^ 2)) = q11EdgeS005G035082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F03LogY ^ 2) 0 q11EdgeS005G035082F03LogP0 q11EdgeS005G035082F03LogP1 q11EdgeS005G035082F03LogP0_exact hBridge19
theorem q11EdgeS005G035082F03LogP2_exact : (q11EdgeS005G035082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082F03LogP2 := by
  have hBridge1 : q11EdgeS005G035082F03LogP2 = N3.frac (9200504908824523387361724321081354288244400881) (12741407422451311463174109175483565085249287693041) := by simp only [q11EdgeS005G035082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F03LogP1 = N3.frac (95919262449335604695641) (3569510809964204529635929) := by simp only [q11EdgeS005G035082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge10 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge9.trans hBridge8
  have hInt11 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12741407422451311463174109175483565085249287693041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95919262449335604695641 : Int) * (95919262449335604695641 : Int) * (12741407422451311463174109175483565085249287693041 : Int) = (9200504908824523387361724321081354288244400881 : Int) * 3569510809964204529635929 * 3569510809964204529635929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F03LogP1 * (q11EdgeS005G035082F03LogY ^ 2)) = N3.frac (9200504908824523387361724321081354288244400881) (12741407422451311463174109175483565085249287693041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12741407422451311463174109175483565085249287693041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12741407422451311463174109175483565085249287693041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9200504908824523387361724321081354288244400881 : Int) * 12741407422451311463174109175483565085249287693041 = (9200504908824523387361724321081354288244400881 : Int) * 12741407422451311463174109175483565085249287693041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F03LogP1 * (q11EdgeS005G035082F03LogY ^ 2)) = q11EdgeS005G035082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F03LogY ^ 2) 1 q11EdgeS005G035082F03LogP1 q11EdgeS005G035082F03LogP2 q11EdgeS005G035082F03LogP1_exact hBridge19
theorem q11EdgeS005G035082F03LogP3_exact : (q11EdgeS005G035082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082F03LogP3 := by
  have hBridge1 : q11EdgeS005G035082F03LogP3 = N3.frac (882505645015940007529357305477481183291215738825312169910890397259721) (45480591528598108294689989426368796203658896173980245928920588256036870089) := by simp only [q11EdgeS005G035082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F03LogP2 = N3.frac (9200504908824523387361724321081354288244400881) (12741407422451311463174109175483565085249287693041) := by simp only [q11EdgeS005G035082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge10 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge9.trans hBridge8
  have hInt11 : (12741407422451311463174109175483565085249287693041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (45480591528598108294689989426368796203658896173980245928920588256036870089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9200504908824523387361724321081354288244400881 : Int) * (95919262449335604695641 : Int) * (45480591528598108294689989426368796203658896173980245928920588256036870089 : Int) = (882505645015940007529357305477481183291215738825312169910890397259721 : Int) * 12741407422451311463174109175483565085249287693041 * 3569510809964204529635929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F03LogP2 * (q11EdgeS005G035082F03LogY ^ 2)) = N3.frac (882505645015940007529357305477481183291215738825312169910890397259721) (45480591528598108294689989426368796203658896173980245928920588256036870089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45480591528598108294689989426368796203658896173980245928920588256036870089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (45480591528598108294689989426368796203658896173980245928920588256036870089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (882505645015940007529357305477481183291215738825312169910890397259721 : Int) * 45480591528598108294689989426368796203658896173980245928920588256036870089 = (882505645015940007529357305477481183291215738825312169910890397259721 : Int) * 45480591528598108294689989426368796203658896173980245928920588256036870089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F03LogP2 * (q11EdgeS005G035082F03LogY ^ 2)) = q11EdgeS005G035082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F03LogY ^ 2) 2 q11EdgeS005G035082F03LogP2 q11EdgeS005G035082F03LogP3 q11EdgeS005G035082F03LogP2_exact hBridge19
theorem q11EdgeS005G035082F03LogP4_exact : (q11EdgeS005G035082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082F03LogP4 := by
  have hBridge1 : q11EdgeS005G035082F03LogP4 = N3.frac (84649290577304151409044498391210388086446305983362309982733714795678806665380387246633576161) (162343463104897372537244230690281548534879410851798428658849408748784194376361794500871703839827681) := by simp only [q11EdgeS005G035082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F03LogP3 = N3.frac (882505645015940007529357305477481183291215738825312169910890397259721) (45480591528598108294689989426368796203658896173980245928920588256036870089) := by simp only [q11EdgeS005G035082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge10 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge9.trans hBridge8
  have hInt11 : (45480591528598108294689989426368796203658896173980245928920588256036870089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (162343463104897372537244230690281548534879410851798428658849408748784194376361794500871703839827681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (882505645015940007529357305477481183291215738825312169910890397259721 : Int) * (95919262449335604695641 : Int) * (162343463104897372537244230690281548534879410851798428658849408748784194376361794500871703839827681 : Int) = (84649290577304151409044498391210388086446305983362309982733714795678806665380387246633576161 : Int) * 45480591528598108294689989426368796203658896173980245928920588256036870089 * 3569510809964204529635929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F03LogP3 * (q11EdgeS005G035082F03LogY ^ 2)) = N3.frac (84649290577304151409044498391210388086446305983362309982733714795678806665380387246633576161) (162343463104897372537244230690281548534879410851798428658849408748784194376361794500871703839827681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162343463104897372537244230690281548534879410851798428658849408748784194376361794500871703839827681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (162343463104897372537244230690281548534879410851798428658849408748784194376361794500871703839827681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (84649290577304151409044498391210388086446305983362309982733714795678806665380387246633576161 : Int) * 162343463104897372537244230690281548534879410851798428658849408748784194376361794500871703839827681 = (84649290577304151409044498391210388086446305983362309982733714795678806665380387246633576161 : Int) * 162343463104897372537244230690281548534879410851798428658849408748784194376361794500871703839827681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F03LogP3 * (q11EdgeS005G035082F03LogY ^ 2)) = q11EdgeS005G035082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F03LogY ^ 2) 3 q11EdgeS005G035082F03LogP3 q11EdgeS005G035082F03LogP4 q11EdgeS005G035082F03LogP3_exact hBridge19
theorem q11EdgeS005G035082F03LogP5_exact : (q11EdgeS005G035082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082F03LogP5 := by
  have hBridge1 : q11EdgeS005G035082F03LogP5 = N3.frac (8119497519034508321301795122421985649816193799808037743605562913219015911962904971140027550515786057618363798214201) (579486746479956174589918401351294908379437622308150485477371459603563666217923828683008263524384882932357311350925026350649) := by simp only [q11EdgeS005G035082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F03LogP4 = N3.frac (84649290577304151409044498391210388086446305983362309982733714795678806665380387246633576161) (162343463104897372537244230690281548534879410851798428658849408748784194376361794500871703839827681) := by simp only [q11EdgeS005G035082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge10 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge9.trans hBridge8
  have hInt11 : (162343463104897372537244230690281548534879410851798428658849408748784194376361794500871703839827681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (579486746479956174589918401351294908379437622308150485477371459603563666217923828683008263524384882932357311350925026350649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (84649290577304151409044498391210388086446305983362309982733714795678806665380387246633576161 : Int) * (95919262449335604695641 : Int) * (579486746479956174589918401351294908379437622308150485477371459603563666217923828683008263524384882932357311350925026350649 : Int) = (8119497519034508321301795122421985649816193799808037743605562913219015911962904971140027550515786057618363798214201 : Int) * 162343463104897372537244230690281548534879410851798428658849408748784194376361794500871703839827681 * 3569510809964204529635929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F03LogP4 * (q11EdgeS005G035082F03LogY ^ 2)) = N3.frac (8119497519034508321301795122421985649816193799808037743605562913219015911962904971140027550515786057618363798214201) (579486746479956174589918401351294908379437622308150485477371459603563666217923828683008263524384882932357311350925026350649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (579486746479956174589918401351294908379437622308150485477371459603563666217923828683008263524384882932357311350925026350649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (579486746479956174589918401351294908379437622308150485477371459603563666217923828683008263524384882932357311350925026350649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8119497519034508321301795122421985649816193799808037743605562913219015911962904971140027550515786057618363798214201 : Int) * 579486746479956174589918401351294908379437622308150485477371459603563666217923828683008263524384882932357311350925026350649 = (8119497519034508321301795122421985649816193799808037743605562913219015911962904971140027550515786057618363798214201 : Int) * 579486746479956174589918401351294908379437622308150485477371459603563666217923828683008263524384882932357311350925026350649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F03LogP4 * (q11EdgeS005G035082F03LogY ^ 2)) = q11EdgeS005G035082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F03LogY ^ 2) 4 q11EdgeS005G035082F03LogP4 q11EdgeS005G035082F03LogP5 q11EdgeS005G035082F03LogP4_exact hBridge19
theorem q11EdgeS005G035082F03LogP6_exact : (q11EdgeS005G035082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082F03LogP6 := by
  have hBridge1 : q11EdgeS005G035082F03LogP6 = N3.frac (778816213485000318252254734451769096861398670522807171476377408400603984012522305809934920120735943013114078175301305509670338665928997841) (2068484205791190012864965854514813472081217755897224112403412469390657479928783242464063326574087030188443206794617548176367501061863508971462867921) := by simp only [q11EdgeS005G035082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F03LogP5 = N3.frac (8119497519034508321301795122421985649816193799808037743605562913219015911962904971140027550515786057618363798214201) (579486746479956174589918401351294908379437622308150485477371459603563666217923828683008263524384882932357311350925026350649) := by simp only [q11EdgeS005G035082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge10 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge9.trans hBridge8
  have hInt11 : (579486746479956174589918401351294908379437622308150485477371459603563666217923828683008263524384882932357311350925026350649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2068484205791190012864965854514813472081217755897224112403412469390657479928783242464063326574087030188443206794617548176367501061863508971462867921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8119497519034508321301795122421985649816193799808037743605562913219015911962904971140027550515786057618363798214201 : Int) * (95919262449335604695641 : Int) * (2068484205791190012864965854514813472081217755897224112403412469390657479928783242464063326574087030188443206794617548176367501061863508971462867921 : Int) = (778816213485000318252254734451769096861398670522807171476377408400603984012522305809934920120735943013114078175301305509670338665928997841 : Int) * 579486746479956174589918401351294908379437622308150485477371459603563666217923828683008263524384882932357311350925026350649 * 3569510809964204529635929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F03LogP5 * (q11EdgeS005G035082F03LogY ^ 2)) = N3.frac (778816213485000318252254734451769096861398670522807171476377408400603984012522305809934920120735943013114078175301305509670338665928997841) (2068484205791190012864965854514813472081217755897224112403412469390657479928783242464063326574087030188443206794617548176367501061863508971462867921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2068484205791190012864965854514813472081217755897224112403412469390657479928783242464063326574087030188443206794617548176367501061863508971462867921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2068484205791190012864965854514813472081217755897224112403412469390657479928783242464063326574087030188443206794617548176367501061863508971462867921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (778816213485000318252254734451769096861398670522807171476377408400603984012522305809934920120735943013114078175301305509670338665928997841 : Int) * 2068484205791190012864965854514813472081217755897224112403412469390657479928783242464063326574087030188443206794617548176367501061863508971462867921 = (778816213485000318252254734451769096861398670522807171476377408400603984012522305809934920120735943013114078175301305509670338665928997841 : Int) * 2068484205791190012864965854514813472081217755897224112403412469390657479928783242464063326574087030188443206794617548176367501061863508971462867921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F03LogP5 * (q11EdgeS005G035082F03LogY ^ 2)) = q11EdgeS005G035082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F03LogY ^ 2) 5 q11EdgeS005G035082F03LogP5 q11EdgeS005G035082F03LogP6 q11EdgeS005G035082F03LogP5_exact hBridge19
def q11EdgeS005G035082F03LogPositive : QI := ⟨((2684733874857 : Rat) / 1099511627776), ((1342366937569 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082F03LogPositive_exact : logPos q11EdgeS005G035082F03LogArgument q11EdgeS005G035082F03LogK = q11EdgeS005G035082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082F03LogArgument q11EdgeS005G035082F03LogK q11EdgeS005G035082F03LogDown q11EdgeS005G035082F03LogUp q11EdgeS005G035082F03LogY q11EdgeS005G035082F03LogH0 q11EdgeS005G035082F03LogP6 q11EdgeS005G035082F03LogPositive
    q11EdgeS005G035082F03LogDown_exact q11EdgeS005G035082F03LogUp_exact q11EdgeS005G035082F03LogY_exact q11EdgeS005G035082F03LogH0_exact q11EdgeS005G035082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F03LogDown = N3.frac (789803277147) (1099511627776) := by simp only [q11EdgeS005G035082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082F03LogUp = N3.frac (197450819287) (274877906944) := by simp only [q11EdgeS005G035082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082F03LogY = N3.frac (-309708350629) (1889314904923) := by simp only [q11EdgeS005G035082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082F03LogH0 = N3.frac (2026202747731612927031568812733722719889613137475211838033299841425274518704187636730342157603512070726248282261654199768183052) (2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785) := by simp only [q11EdgeS005G035082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082F03LogP6 = N3.frac (778816213485000318252254734451769096861398670522807171476377408400603984012522305809934920120735943013114078175301305509670338665928997841) (2068484205791190012864965854514813472081217755897224112403412469390657479928783242464063326574087030188443206794617548176367501061863508971462867921) := by simp only [q11EdgeS005G035082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (789803277147 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1889314904923 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-309708350629 : Int) * 1 < (0 : Int) * 1889314904923 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G035082F03LogY) = N3.frac (309708350629) (1889314904923) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-309708350629) (1889314904923))
  have hInt18 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-309708350629 : Int) * (2026202747731612927031568812733722719889613137475211838033299841425274518704187636730342157603512070726248282261654199768183052 : Int) * (3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555 : Int) = (-627531911039905610792802106006077036144035857756337687729668785066029019741415763327087688070208894762318749676401360023354847187071339708 : Int) * 1889314904923 * 2007921576553048144954067260682236857534751361297741432179092107526348103445106066386623633111993619360618083830955216304998785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogH0) = N3.frac (-627531911039905610792802106006077036144035857756337687729668785066029019741415763327087688070208894762318749676401360023354847187071339708) (3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-627531911039905610792802106006077036144035857756337687729668785066029019741415763327087688070208894762318749676401360023354847187071339708 : Int) * (3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555 : Int) = (-1255063822079811221585604212012154072288071715512675375459337570132058039482831526654175376140417789524637499352802720046709694374142679416 : Int) * 1 * 3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogH0)) = N3.frac (-1255063822079811221585604212012154072288071715512675375459337570132058039482831526654175376140417789524637499352802720046709694374142679416) (3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2068484205791190012864965854514813472081217755897224112403412469390657479928783242464063326574087030188443206794617548176367501061863508971462867921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3908018040599109325147000110260296265300205439417023396485076294627562684436107892547067460090572336756006008018558080620981137304201756993622525826389021675083 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (309708350629 : Int) * (778816213485000318252254734451769096861398670522807171476377408400603984012522305809934920120735943013114078175301305509670338665928997841 : Int) * (3908018040599109325147000110260296265300205439417023396485076294627562684436107892547067460090572336756006008018558080620981137304201756993622525826389021675083 : Int) = (241205884921562596597445897767413789540096722865632010204961621991668588775924568614466888072423994452228497668692333254510430797748714159359011991989 : Int) * 1889314904923 * 2068484205791190012864965854514813472081217755897224112403412469390657479928783242464063326574087030188443206794617548176367501061863508971462867921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G035082F03LogY) * q11EdgeS005G035082F03LogP6) = N3.frac (241205884921562596597445897767413789540096722865632010204961621991668588775924568614466888072423994452228497668692333254510430797748714159359011991989) (3908018040599109325147000110260296265300205439417023396485076294627562684436107892547067460090572336756006008018558080620981137304201756993622525826389021675083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1889314904923 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-309708350629 : Int) * (-309708350629 : Int) * (3569510809964204529635929 : Int) = (95919262449335604695641 : Int) * 1889314904923 * 1889314904923 := by decide +kernel
  have hBridge37 : (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) = N3.frac (95919262449335604695641) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G035082F03LogY ^ 2) = (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogY) := pow_two q11EdgeS005G035082F03LogY
  have hBridge39 : (q11EdgeS005G035082F03LogY ^ 2) = N3.frac (95919262449335604695641) (3569510809964204529635929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3569510809964204529635929 - (95919262449335604695641 : Int) * 1) * (3569510809964204529635929 : Int) = (3473591547514868924940288 : Int) * 1 * 3569510809964204529635929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G035082F03LogY ^ 2)) = N3.frac (3473591547514868924940288) (3569510809964204529635929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3908018040599109325147000110260296265300205439417023396485076294627562684436107892547067460090572336756006008018558080620981137304201756993622525826389021675083 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3569510809964204529635929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3803002471785991391084570641916423881681152936800412004566017884974266128728229549055710362324018190241805938429914601378579582640690107366890215498232444747776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3473591547514868924940288 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (241205884921562596597445897767413789540096722865632010204961621991668588775924568614466888072423994452228497668692333254510430797748714159359011991989 : Int) * 3569510809964204529635929 * (3803002471785991391084570641916423881681152936800412004566017884974266128728229549055710362324018190241805938429914601378579582640690107366890215498232444747776 : Int) = (241205884921562596597445897767413789540096722865632010204961621991668588775924568614466888072423994452228497668692333254510430797748714159359011991989 : Int) * 3908018040599109325147000110260296265300205439417023396485076294627562684436107892547067460090572336756006008018558080620981137304201756993622525826389021675083 * (3473591547514868924940288 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G035082F03LogY) * q11EdgeS005G035082F03LogP6) / ((1 : Rat) - (q11EdgeS005G035082F03LogY ^ 2))) = N3.frac (241205884921562596597445897767413789540096722865632010204961621991668588775924568614466888072423994452228497668692333254510430797748714159359011991989) (3803002471785991391084570641916423881681152936800412004566017884974266128728229549055710362324018190241805938429914601378579582640690107366890215498232444747776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3803002471785991391084570641916423881681152936800412004566017884974266128728229549055710362324018190241805938429914601378579582640690107366890215498232444747776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1901501235892995695542285320958211940840576468400206002283008942487133064364114774527855181162009095120902969214957300689289791320345053683445107749116222373888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (241205884921562596597445897767413789540096722865632010204961621991668588775924568614466888072423994452228497668692333254510430797748714159359011991989 : Int) * (1901501235892995695542285320958211940840576468400206002283008942487133064364114774527855181162009095120902969214957300689289791320345053683445107749116222373888 : Int) = (241205884921562596597445897767413789540096722865632010204961621991668588775924568614466888072423994452228497668692333254510430797748714159359011991989 : Int) * 1 * 3803002471785991391084570641916423881681152936800412004566017884974266128728229549055710362324018190241805938429914601378579582640690107366890215498232444747776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G035082F03LogY) * q11EdgeS005G035082F03LogP6) / ((1 : Rat) - (q11EdgeS005G035082F03LogY ^ 2)))) = N3.frac (241205884921562596597445897767413789540096722865632010204961621991668588775924568614466888072423994452228497668692333254510430797748714159359011991989) (1901501235892995695542285320958211940840576468400206002283008942487133064364114774527855181162009095120902969214957300689289791320345053683445107749116222373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G035082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G035082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G035082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G035082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((197450819287 : Int) * 1099511627776 - (789803277147 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G035082F03LogUp - q11EdgeS005G035082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (789803277147 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (789803277147 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (789803277147 : Int) = (1 : Int) * 1099511627776 * (789803277147 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082F03LogUp - q11EdgeS005G035082F03LogDown) / q11EdgeS005G035082F03LogDown) = N3.frac (1) (789803277147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1901501235892995695542285320958211940840576468400206002283008942487133064364114774527855181162009095120902969214957300689289791320345053683445107749116222373888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (244025991939601114261259949522970532407873980111359770292986147619182076593394729397741414915791167207182547715919520255125523219444281889375455494469915204648960 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1255063822079811221585604212012154072288071715512675375459337570132058039482831526654175376140417789524637499352802720046709694374142679416 : Int) * 1901501235892995695542285320958211940840576468400206002283008942487133064364114774527855181162009095120902969214957300689289791320345053683445107749116222373888 - (241205884921562596597445897767413789540096722865632010204961621991668588775924568614466888072423994452228497668692333254510430797748714159359011991989 : Int) * 3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555) * (244025991939601114261259949522970532407873980111359770292986147619182076593394729397741414915791167207182547715919520255125523219444281889375455494469915204648960 : Int) = (-80732946030364710406807570723518545680379642164317597695071994679826817851662889419752103958261139622933660811636791318801234941498214187589098991730086911688807 : Int) * 3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555 * 1901501235892995695542285320958211940840576468400206002283008942487133064364114774527855181162009095120902969214957300689289791320345053683445107749116222373888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F03LogY) * q11EdgeS005G035082F03LogP6) / ((1 : Rat) - (q11EdgeS005G035082F03LogY ^ 2))))) = N3.frac (-80732946030364710406807570723518545680379642164317597695071994679826817851662889419752103958261139622933660811636791318801234941498214187589098991730086911688807) (244025991939601114261259949522970532407873980111359770292986147619182076593394729397741414915791167207182547715919520255125523219444281889375455494469915204648960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G035082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (244025991939601114261259949522970532407873980111359770292986147619182076593394729397741414915791167207182547715919520255125523219444281889375455494469915204648960 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (23272132104835616518140788032815030327594182978759743718432059060972411784495804729246274463252178879469160815803482079994728395409038723886056470343581696000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-80732946030364710406807570723518545680379642164317597695071994679826817851662889419752103958261139622933660811636791318801234941498214187589098991730086911688807 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 244025991939601114261259949522970532407873980111359770292986147619182076593394729397741414915791167207182547715919520255125523219444281889375455494469915204648960) * (23272132104835616518140788032815030327594182978759743718432059060972411784495804729246274463252178879469160815803482079994728395409038723886056470343581696000000000000000000000 : Int) = (56824757304644498686126143828769266950008806185373662247032842264043899157660517393691459342788926219486887974844846407961178060964291187719017258687024834730383745421491540553 : Int) * 244025991939601114261259949522970532407873980111359770292986147619182076593394729397741414915791167207182547715919520255125523219444281889375455494469915204648960 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F03LogY) * q11EdgeS005G035082F03LogP6) / ((1 : Rat) - (q11EdgeS005G035082F03LogY ^ 2))))) + ((q11EdgeS005G035082F03LogK : Rat) * L2.lo)) = N3.frac (56824757304644498686126143828769266950008806185373662247032842264043899157660517393691459342788926219486887974844846407961178060964291187719017258687024834730383745421491540553) (23272132104835616518140788032815030327594182978759743718432059060972411784495804729246274463252178879469160815803482079994728395409038723886056470343581696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1901501235892995695542285320958211940840576468400206002283008942487133064364114774527855181162009095120902969214957300689289791320345053683445107749116222373888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (732077975818803342783779848568911597223621940334079310878958442857546229780184188193224244747373501621547643147758560765376569658332845668126366483409745613946880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1255063822079811221585604212012154072288071715512675375459337570132058039482831526654175376140417789524637499352802720046709694374142679416 : Int) * 1901501235892995695542285320958211940840576468400206002283008942487133064364114774527855181162009095120902969214957300689289791320345053683445107749116222373888 + (241205884921562596597445897767413789540096722865632010204961621991668588775924568614466888072423994452228497668692333254510430797748714159359011991989 : Int) * 3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555) * (732077975818803342783779848568911597223621940334079310878958442857546229780184188193224244747373501621547643147758560765376569658332845668126366483409745613946880 : Int) = (-242198837905365599830819512790522295760230308547078316478679336181660004621403854901794394041643915053034506706694430751510608218521610848500787072483821501234891 : Int) * 3793596162498162422049735108818007384608235064338687175832079257839602059777791936564894355551971059573288807103595598097549678851905518555 * 1901501235892995695542285320958211940840576468400206002283008942487133064364114774527855181162009095120902969214957300689289791320345053683445107749116222373888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F03LogY) * q11EdgeS005G035082F03LogP6) / ((1 : Rat) - (q11EdgeS005G035082F03LogY ^ 2))))) = N3.frac (-242198837905365599830819512790522295760230308547078316478679336181660004621403854901794394041643915053034506706694430751510608218521610848500787072483821501234891) (732077975818803342783779848568911597223621940334079310878958442857546229780184188193224244747373501621547643147758560765376569658332845668126366483409745613946880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (732077975818803342783779848568911597223621940334079310878958442857546229780184188193224244747373501621547643147758560765376569658332845668126366483409745613946880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (789803277147 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (732077975818803342783779848568911597223621940334079310878958442857546229780184188193224244747373501621547643147758560765376569658332845668126366483409745613946880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-242198837905365599830819512790522295760230308547078316478679336181660004621403854901794394041643915053034506706694430751510608218521610848500787072483821501234891 : Int) * 789803277147 + (1 : Int) * 732077975818803342783779848568911597223621940334079310878958442857546229780184188193224244747373501621547643147758560765376569658332845668126366483409745613946880) * (732077975818803342783779848568911597223621940334079310878958442857546229780184188193224244747373501621547643147758560765376569658332845668126366483409745613946880 : Int) = (-242198837904438688032652147996905242657135618815791341140091453953733341112064773375158313492971134091538857328321837363895444736760129707116012699251429185371851 : Int) * 732077975818803342783779848568911597223621940334079310878958442857546229780184188193224244747373501621547643147758560765376569658332845668126366483409745613946880 * 789803277147 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F03LogY) * q11EdgeS005G035082F03LogP6) / ((1 : Rat) - (q11EdgeS005G035082F03LogY ^ 2))))) + ((q11EdgeS005G035082F03LogUp - q11EdgeS005G035082F03LogDown) / q11EdgeS005G035082F03LogDown)) = N3.frac (-242198837904438688032652147996905242657135618815791341140091453953733341112064773375158313492971134091538857328321837363895444736760129707116012699251429185371851) (732077975818803342783779848568911597223621940334079310878958442857546229780184188193224244747373501621547643147758560765376569658332845668126366483409745613946880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G035082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (732077975818803342783779848568911597223621940334079310878958442857546229780184188193224244747373501621547643147758560765376569658332845668126366483409745613946880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (69816396314506849554422364098445090982782548936279231155296177182917235353487414187738823389756536638407482447410446239984185186227116171658169411030745088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-242198837904438688032652147996905242657135618815791341140091453953733341112064773375158313492971134091538857328321837363895444736760129707116012699251429185371851 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 732077975818803342783779848568911597223621940334079310878958442857546229780184188193224244747373501621547643147758560765376569658332845668126366483409745613946880) * (69816396314506849554422364098445090982782548936279231155296177182917235353487414187738823389756536638407482447410446239984185186227116171658169411030745088000000000000000000000 : Int) = (170474271931734346277217969686393021926528114863440351129947691549582128313134266782164635987821603252008010238543064175722451978105194567901847628204568436187217850981351508261 : Int) * 732077975818803342783779848568911597223621940334079310878958442857546229780184188193224244747373501621547643147758560765376569658332845668126366483409745613946880 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F03LogY) * q11EdgeS005G035082F03LogP6) / ((1 : Rat) - (q11EdgeS005G035082F03LogY ^ 2))))) + ((q11EdgeS005G035082F03LogUp - q11EdgeS005G035082F03LogDown) / q11EdgeS005G035082F03LogDown)) + ((q11EdgeS005G035082F03LogK : Rat) * L2.hi)) = N3.frac (170474271931734346277217969686393021926528114863440351129947691549582128313134266782164635987821603252008010238543064175722451978105194567901847628204568436187217850981351508261) (69816396314506849554422364098445090982782548936279231155296177182917235353487414187738823389756536638407482447410446239984185186227116171658169411030745088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23272132104835616518140788032815030327594182978759743718432059060972411784495804729246274463252178879469160815803482079994728395409038723886056470343581696000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2684733874857 : Int) * 23272132104835616518140788032815030327594182978759743718432059060972411784495804729246274463252178879469160815803482079994728395409038723886056470343581696000000000000000000000 ≤ (56824757304644498686126143828769266950008806185373662247032842264043899157660517393691459342788926219486887974844846407961178060964291187719017258687024834730383745421491540553 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (56824757304644498686126143828769266950008806185373662247032842264043899157660517393691459342788926219486887974844846407961178060964291187719017258687024834730383745421491540553 : Int) * 1099511627776 < ((2684733874857 : Int)+1) * 23272132104835616518140788032815030327594182978759743718432059060972411784495804729246274463252178879469160815803482079994728395409038723886056470343581696000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F03LogY) * q11EdgeS005G035082F03LogP6) / ((1 : Rat) - (q11EdgeS005G035082F03LogY ^ 2))))) + ((q11EdgeS005G035082F03LogK : Rat) * L2.lo))) = N3.frac (2684733874857) 1099511627776 := root129_rdn_cert (2684733874857 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (69816396314506849554422364098445090982782548936279231155296177182917235353487414187738823389756536638407482447410446239984185186227116171658169411030745088000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2684733875138 : Int)-1) * 69816396314506849554422364098445090982782548936279231155296177182917235353487414187738823389756536638407482447410446239984185186227116171658169411030745088000000000000000000000 < (170474271931734346277217969686393021926528114863440351129947691549582128313134266782164635987821603252008010238543064175722451978105194567901847628204568436187217850981351508261 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (170474271931734346277217969686393021926528114863440351129947691549582128313134266782164635987821603252008010238543064175722451978105194567901847628204568436187217850981351508261 : Int) * 1099511627776 ≤ (2684733875138 : Int) * 69816396314506849554422364098445090982782548936279231155296177182917235353487414187738823389756536638407482447410446239984185186227116171658169411030745088000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F03LogY) * q11EdgeS005G035082F03LogP6) / ((1 : Rat) - (q11EdgeS005G035082F03LogY ^ 2))))) + ((q11EdgeS005G035082F03LogUp - q11EdgeS005G035082F03LogDown) / q11EdgeS005G035082F03LogDown)) + ((q11EdgeS005G035082F03LogK : Rat) * L2.hi))) = N3.frac (2684733875138) 1099511627776 := root129_rup_cert (2684733875138 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G035082F03LogPositive.lo = N3.frac (2684733874857) (1099511627776) := by simp only [q11EdgeS005G035082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G035082F03LogPositive.hi = N3.frac (1342366937569) (549755813888) := by simp only [q11EdgeS005G035082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2684733874857 : Int) * 1099511627776 = (2684733874857 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F03LogY) * q11EdgeS005G035082F03LogP6) / ((1 : Rat) - (q11EdgeS005G035082F03LogY ^ 2))))) + ((q11EdgeS005G035082F03LogK : Rat) * L2.lo))) = q11EdgeS005G035082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2684733875138 : Int) * 549755813888 = (1342366937569 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G035082F03LogY * q11EdgeS005G035082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F03LogY) * q11EdgeS005G035082F03LogP6) / ((1 : Rat) - (q11EdgeS005G035082F03LogY ^ 2))))) + ((q11EdgeS005G035082F03LogUp - q11EdgeS005G035082F03LogDown) / q11EdgeS005G035082F03LogDown)) + ((q11EdgeS005G035082F03LogK : Rat) * L2.hi))) = q11EdgeS005G035082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G035082F03LogValue : QI := ⟨((2684733874857 : Rat) / 1099511627776), ((1342366937569 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082F03LogValue_exact : logI q11EdgeS005G035082F03LogArgument = q11EdgeS005G035082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082F03LogArgument q11EdgeS005G035082F03LogK q11EdgeS005G035082F03LogPositive q11EdgeS005G035082F03LogValue q11EdgeS005G035082F03LogK_exact q11EdgeS005G035082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F03LogArgument = N3.frac (760436081420510664618159548802811349256361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 66164285611861082016257581382184025000000 < (760436081420510664618159548802811349256361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082F03LogPositive.lo = N3.frac (2684733874857) (1099511627776) := by simp only [q11EdgeS005G035082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082F03LogPositive.hi = N3.frac (1342366937569) (549755813888) := by simp only [q11EdgeS005G035082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082F03LogValue.lo = N3.frac (2684733874857) (1099511627776) := by simp only [q11EdgeS005G035082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082F03LogValue.hi = N3.frac (1342366937569) (549755813888) := by simp only [q11EdgeS005G035082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2684733874857 : Int) * 1099511627776 = (2684733874857 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082F03LogPositive.lo = q11EdgeS005G035082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1342366937569 : Int) * 549755813888 = (1342366937569 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082F03LogPositive.hi = q11EdgeS005G035082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082F03AtanMagnitude : Rat := ((869638977670924768269 : Rat) / 64530070013750000000)
def q11EdgeS005G035082F03AtanReduced : Rat := ((64530070013750000000 : Rat) / 869638977670924768269)
def q11EdgeS005G035082F03AtanRatio : Rat := ((64530070013750000000 : Rat) / 869638977670924768269)
def q11EdgeS005G035082F03AtanDown : Rat := ((81587376075 : Rat) / 1099511627776)
def q11EdgeS005G035082F03AtanUp : Rat := ((20396844019 : Rat) / 274877906944)
def q11EdgeS005G035082F03AtanIndex : Nat := 0
theorem q11EdgeS005G035082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082F03AtanArgument = q11EdgeS005G035082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082F03AtanArgument = N3.frac (869638977670924768269) (64530070013750000000) := by simp only [q11EdgeS005G035082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 64530070013750000000 ≤ (869638977670924768269 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G035082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G035082F03AtanMagnitude = N3.frac (869638977670924768269) (64530070013750000000) := by simp only [q11EdgeS005G035082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (869638977670924768269 : Int) * 64530070013750000000 = (869638977670924768269 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082F03AtanArgument = q11EdgeS005G035082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G035082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082F03AtanMagnitude = q11EdgeS005G035082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G035082F03AtanMagnitude = N3.frac (869638977670924768269) (64530070013750000000) := by simp only [q11EdgeS005G035082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 64530070013750000000 < (869638977670924768269 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (869638977670924768269 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (869638977670924768269 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 64530070013750000000 * (869638977670924768269 : Int) = (64530070013750000000 : Int) * 1 * (869638977670924768269 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082F03AtanMagnitude) = N3.frac (64530070013750000000) (869638977670924768269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082F03AtanReduced = N3.frac (64530070013750000000) (869638977670924768269) := by simp only [q11EdgeS005G035082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (869638977670924768269 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (869638977670924768269 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (64530070013750000000 : Int) * 869638977670924768269 = (64530070013750000000 : Int) * 869638977670924768269 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082F03AtanMagnitude) = q11EdgeS005G035082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082F03AtanIndex_exact : atIdx q11EdgeS005G035082F03AtanReduced = q11EdgeS005G035082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G035082F03AtanReduced = N3.frac (64530070013750000000) (869638977670924768269) := by simp only [q11EdgeS005G035082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (869638977670924768269 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (64530070013750000000 : Int) * 8 < (1 : Int) * 869638977670924768269 := by decide +kernel
  have hBridge13 : q11EdgeS005G035082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G035082F03AtanIndex]
theorem q11EdgeS005G035082F03AtanRatio_exact : (q11EdgeS005G035082F03AtanReduced - (q11EdgeS005G035082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082F03AtanReduced * ((q11EdgeS005G035082F03AtanIndex : Rat) / 4)) = q11EdgeS005G035082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G035082F03AtanReduced = N3.frac (64530070013750000000) (869638977670924768269) := by simp only [q11EdgeS005G035082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G035082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G035082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G035082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (869638977670924768269 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (869638977670924768269 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((64530070013750000000 : Int) * 1 - (0 : Int) * 869638977670924768269) * (869638977670924768269 : Int) = (64530070013750000000 : Int) * 869638977670924768269 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082F03AtanReduced - ((q11EdgeS005G035082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (64530070013750000000) (869638977670924768269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (869638977670924768269 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64530070013750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 869638977670924768269 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F03AtanReduced * ((q11EdgeS005G035082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082F03AtanReduced * ((q11EdgeS005G035082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (869638977670924768269 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (869638977670924768269 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (64530070013750000000 : Int) * 1 * (869638977670924768269 : Int) = (64530070013750000000 : Int) * 869638977670924768269 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082F03AtanReduced - ((q11EdgeS005G035082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082F03AtanReduced * ((q11EdgeS005G035082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (64530070013750000000) (869638977670924768269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082F03AtanRatio = N3.frac (64530070013750000000) (869638977670924768269) := by simp only [q11EdgeS005G035082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (869638977670924768269 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (869638977670924768269 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (64530070013750000000 : Int) * 869638977670924768269 = (64530070013750000000 : Int) * 869638977670924768269 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082F03AtanReduced - ((q11EdgeS005G035082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082F03AtanReduced * ((q11EdgeS005G035082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082F03AtanDown_exact : rdn q11EdgeS005G035082F03AtanRatio = q11EdgeS005G035082F03AtanDown := by
  have hBridge1 : q11EdgeS005G035082F03AtanRatio = N3.frac (64530070013750000000) (869638977670924768269) := by simp only [q11EdgeS005G035082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (869638977670924768269 : Nat) := by decide +kernel
  have hInt3 : (81587376075 : Int) * 869638977670924768269 ≤ (64530070013750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (64530070013750000000 : Int) * 1099511627776 < ((81587376075 : Int)+1) * 869638977670924768269 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082F03AtanRatio) = N3.frac (81587376075) 1099511627776 := root129_rdn_cert (81587376075 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (81587376075 : Int) * 1099511627776 = (81587376075 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082F03AtanRatio) = q11EdgeS005G035082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082F03AtanUp_exact : rup q11EdgeS005G035082F03AtanRatio = q11EdgeS005G035082F03AtanUp := by
  have hBridge1 : q11EdgeS005G035082F03AtanRatio = N3.frac (64530070013750000000) (869638977670924768269) := by simp only [q11EdgeS005G035082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (869638977670924768269 : Nat) := by decide +kernel
  have hInt3 : ((81587376076 : Int)-1) * 869638977670924768269 < (64530070013750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (64530070013750000000 : Int) * 1099511627776 ≤ (81587376076 : Int) * 869638977670924768269 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082F03AtanRatio) = N3.frac (81587376076) 1099511627776 := root129_rup_cert (81587376076 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082F03AtanUp = N3.frac (20396844019) (274877906944) := by simp only [q11EdgeS005G035082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (81587376076 : Int) * 274877906944 = (20396844019 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082F03AtanRatio) = q11EdgeS005G035082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082F03AtanH0 : Rat := ((198469507776798042064283939706671529981125827046899207592549956641656132113834297717582358916793487755155176499012396370577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G035082F03AtanH1 : Rat := ((163929770655661112365233667047035780286145256962192549209792448682336171854182726698821853149151477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G035082F03AtanH2 : Rat := ((135514438406070672746674838113798510849298412554067213263565785392068475877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G035082F03AtanH3 : Rat := ((16007979781664337374519962643973501422828157537111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G035082F03AtanH4 : Rat := ((13238275516347689580117311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G035082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082F03AtanP1 : Rat := ((6656499934803482405625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G035082F03AtanP2 : Rat := ((44308991382038765516671531433648937031640625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G035082F03AtanP3 : Rat := ((294942798245749106433623425622103612849547029222125506115478515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G035082F03AtanP4 : Rat := ((1963286717293585591812236830001868522278372424972332211028364909765565795532379150390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G035082F03AtanP5 : Rat := ((13068617905665295485064164839990942389904789069980939896462819402966150466242712169621744264054203033447265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G035082F03AtanP6 : Rat := ((86991254237032662175458012175580635002116496305263534438719216250206584545043851622130547227813823192155139693999350070953369140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G035082F03AtanH6_exact : hsum (-q11EdgeS005G035082F03AtanDown ^ 2) 6 0 = q11EdgeS005G035082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge8 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (-6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082F03AtanH5_exact : hsum (-q11EdgeS005G035082F03AtanDown ^ 2) 5 1 = q11EdgeS005G035082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge8 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (-6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6656499934803482405625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH6)) = q11EdgeS005G035082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F03AtanDown ^ 2) 5 0 q11EdgeS005G035082F03AtanH6 q11EdgeS005G035082F03AtanH5 q11EdgeS005G035082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6c73421efbf675a5 : q11EdgeS005G035082F03AtanH4 = N3.frac (13238275516347689580117311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanH4_exact : hsum (-q11EdgeS005G035082F03AtanDown ^ 2) 4 2 = q11EdgeS005G035082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge8 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (-6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F03AtanH4 = N3.frac (13238275516347689580117311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c73421efbf675a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6656499934803482405625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6656499934803482405625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH5) = N3.frac (-6656499934803482405625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6656499934803482405625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13238275516347689580117311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH5)) = N3.frac (13238275516347689580117311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13238275516347689580117311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13238275516347689580117311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH5)) = q11EdgeS005G035082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F03AtanDown ^ 2) 4 1 q11EdgeS005G035082F03AtanH5 q11EdgeS005G035082F03AtanH4 q11EdgeS005G035082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_edd44f54dd3b1805 : q11EdgeS005G035082F03AtanH3 = N3.frac (16007979781664337374519962643973501422828157537111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanH3_exact : hsum (-q11EdgeS005G035082F03AtanDown ^ 2) 3 3 = q11EdgeS005G035082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge8 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (-6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F03AtanH3 = N3.frac (16007979781664337374519962643973501422828157537111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_edd44f54dd3b1805
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F03AtanH4 = N3.frac (13238275516347689580117311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c73421efbf675a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6656499934803482405625 : Int) * (13238275516347689580117311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-9791175567942103674367216557944541912442919375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH4) = N3.frac (-9791175567942103674367216557944541912442919375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-9791175567942103674367216557944541912442919375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16007979781664337374519962643973501422828157537111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH4)) = N3.frac (16007979781664337374519962643973501422828157537111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16007979781664337374519962643973501422828157537111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16007979781664337374519962643973501422828157537111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH4)) = q11EdgeS005G035082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F03AtanDown ^ 2) 3 2 q11EdgeS005G035082F03AtanH4 q11EdgeS005G035082F03AtanH3 q11EdgeS005G035082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c3e122585623571a : q11EdgeS005G035082F03AtanH2 = N3.frac (135514438406070672746674838113798510849298412554067213263565785392068475877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanH2_exact : hsum (-q11EdgeS005G035082F03AtanDown ^ 2) 2 4 = q11EdgeS005G035082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge8 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (-6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F03AtanH2 = N3.frac (135514438406070672746674838113798510849298412554067213263565785392068475877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3e122585623571a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F03AtanH3 = N3.frac (16007979781664337374519962643973501422828157537111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_edd44f54dd3b1805
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6656499934803482405625 : Int) * (16007979781664337374519962643973501422828157537111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-106557116372984126247813888681242973883569501071089302359578421492649375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH3) = N3.frac (-106557116372984126247813888681242973883569501071089302359578421492649375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-106557116372984126247813888681242973883569501071089302359578421492649375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135514438406070672746674838113798510849298412554067213263565785392068475877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH3)) = N3.frac (135514438406070672746674838113798510849298412554067213263565785392068475877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135514438406070672746674838113798510849298412554067213263565785392068475877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135514438406070672746674838113798510849298412554067213263565785392068475877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH3)) = q11EdgeS005G035082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F03AtanDown ^ 2) 2 3 q11EdgeS005G035082F03AtanH3 q11EdgeS005G035082F03AtanH2 q11EdgeS005G035082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6b4b7685d0755553 : q11EdgeS005G035082F03AtanH1 = N3.frac (163929770655661112365233667047035780286145256962192549209792448682336171854182726698821853149151477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanH1_exact : hsum (-q11EdgeS005G035082F03AtanDown ^ 2) 1 5 = q11EdgeS005G035082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge8 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (-6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F03AtanH1 = N3.frac (163929770655661112365233667047035780286145256962192549209792448682336171854182726698821853149151477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b4b7685d0755553
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F03AtanH2 = N3.frac (135514438406070672746674838113798510849298412554067213263565785392068475877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3e122585623571a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6656499934803482405625 : Int) * (135514438406070672746674838113798510849298412554067213263565785392068475877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-180410370082987993061001442673244179420997086423238025376585039991582343642198550982075848321625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH2) = N3.frac (-180410370082987993061001442673244179420997086423238025376585039991582343642198550982075848321625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-180410370082987993061001442673244179420997086423238025376585039991582343642198550982075848321625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163929770655661112365233667047035780286145256962192549209792448682336171854182726698821853149151477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH2)) = N3.frac (163929770655661112365233667047035780286145256962192549209792448682336171854182726698821853149151477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163929770655661112365233667047035780286145256962192549209792448682336171854182726698821853149151477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163929770655661112365233667047035780286145256962192549209792448682336171854182726698821853149151477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH2)) = q11EdgeS005G035082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F03AtanDown ^ 2) 1 4 q11EdgeS005G035082F03AtanH2 q11EdgeS005G035082F03AtanH1 q11EdgeS005G035082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5b9453b923b14c5c : q11EdgeS005G035082F03AtanH0 = N3.frac (198469507776798042064283939706671529981125827046899207592549956641656132113834297717582358916793487755155176499012396370577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanH0_exact : hsum (-q11EdgeS005G035082F03AtanDown ^ 2) 0 6 = q11EdgeS005G035082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge8 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (-6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F03AtanH0 = N3.frac (198469507776798042064283939706671529981125827046899207592549956641656132113834297717582358916793487755155176499012396370577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b9453b923b14c5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F03AtanH1 = N3.frac (163929770655661112365233667047035780286145256962192549209792448682336171854182726698821853149151477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b4b7685d0755553
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6656499934803482405625 : Int) * (163929770655661112365233667047035780286145256962192549209792448682336171854182726698821853149151477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-363732835893919339221836537560384342261519000951002895410813811973734781462474268900333285777125265409367742889160619375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH1) = N3.frac (-363732835893919339221836537560384342261519000951002895410813811973734781462474268900333285777125265409367742889160619375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-363732835893919339221836537560384342261519000951002895410813811973734781462474268900333285777125265409367742889160619375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198469507776798042064283939706671529981125827046899207592549956641656132113834297717582358916793487755155176499012396370577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH1)) = N3.frac (198469507776798042064283939706671529981125827046899207592549956641656132113834297717582358916793487755155176499012396370577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198469507776798042064283939706671529981125827046899207592549956641656132113834297717582358916793487755155176499012396370577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198469507776798042064283939706671529981125827046899207592549956641656132113834297717582358916793487755155176499012396370577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082F03AtanDown ^ 2)) * q11EdgeS005G035082F03AtanH1)) = q11EdgeS005G035082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F03AtanDown ^ 2) 0 5 q11EdgeS005G035082F03AtanH1 q11EdgeS005G035082F03AtanH0 q11EdgeS005G035082F03AtanH1_exact hBridge33
theorem q11EdgeS005G035082F03AtanP0_exact : (q11EdgeS005G035082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G035082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_22217975c244ad3f : q11EdgeS005G035082F03AtanP1 = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanP1_exact : (q11EdgeS005G035082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G035082F03AtanP1 = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22217975c244ad3f
  have hBridge2 : q11EdgeS005G035082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge10 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6656499934803482405625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F03AtanP0 * (q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6656499934803482405625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6656499934803482405625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F03AtanP0 * (q11EdgeS005G035082F03AtanDown ^ 2)) = q11EdgeS005G035082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F03AtanDown ^ 2) 0 q11EdgeS005G035082F03AtanP0 q11EdgeS005G035082F03AtanP1 q11EdgeS005G035082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5744f0e8171ad32b : q11EdgeS005G035082F03AtanP2 = N3.frac (44308991382038765516671531433648937031640625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanP2_exact : (q11EdgeS005G035082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G035082F03AtanP2 = N3.frac (44308991382038765516671531433648937031640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5744f0e8171ad32b
  have hBridge2 : q11EdgeS005G035082F03AtanP1 = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22217975c244ad3f
  have hBridge3 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge10 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6656499934803482405625 : Int) * (6656499934803482405625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (44308991382038765516671531433648937031640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F03AtanP1 * (q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (44308991382038765516671531433648937031640625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44308991382038765516671531433648937031640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (44308991382038765516671531433648937031640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F03AtanP1 * (q11EdgeS005G035082F03AtanDown ^ 2)) = q11EdgeS005G035082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F03AtanDown ^ 2) 1 q11EdgeS005G035082F03AtanP1 q11EdgeS005G035082F03AtanP2 q11EdgeS005G035082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_18c7196ac7515875 : q11EdgeS005G035082F03AtanP3 = N3.frac (294942798245749106433623425622103612849547029222125506115478515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanP3_exact : (q11EdgeS005G035082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G035082F03AtanP3 = N3.frac (294942798245749106433623425622103612849547029222125506115478515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_18c7196ac7515875
  have hBridge2 : q11EdgeS005G035082F03AtanP2 = N3.frac (44308991382038765516671531433648937031640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5744f0e8171ad32b
  have hBridge3 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge10 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44308991382038765516671531433648937031640625 : Int) * (6656499934803482405625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (294942798245749106433623425622103612849547029222125506115478515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F03AtanP2 * (q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (294942798245749106433623425622103612849547029222125506115478515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294942798245749106433623425622103612849547029222125506115478515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (294942798245749106433623425622103612849547029222125506115478515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F03AtanP2 * (q11EdgeS005G035082F03AtanDown ^ 2)) = q11EdgeS005G035082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F03AtanDown ^ 2) 2 q11EdgeS005G035082F03AtanP2 q11EdgeS005G035082F03AtanP3 q11EdgeS005G035082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ea39ca0e4fd00a67 : q11EdgeS005G035082F03AtanP4 = N3.frac (1963286717293585591812236830001868522278372424972332211028364909765565795532379150390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanP4_exact : (q11EdgeS005G035082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G035082F03AtanP4 = N3.frac (1963286717293585591812236830001868522278372424972332211028364909765565795532379150390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea39ca0e4fd00a67
  have hBridge2 : q11EdgeS005G035082F03AtanP3 = N3.frac (294942798245749106433623425622103612849547029222125506115478515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_18c7196ac7515875
  have hBridge3 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge10 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (294942798245749106433623425622103612849547029222125506115478515625 : Int) * (6656499934803482405625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1963286717293585591812236830001868522278372424972332211028364909765565795532379150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F03AtanP3 * (q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (1963286717293585591812236830001868522278372424972332211028364909765565795532379150390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1963286717293585591812236830001868522278372424972332211028364909765565795532379150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1963286717293585591812236830001868522278372424972332211028364909765565795532379150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F03AtanP3 * (q11EdgeS005G035082F03AtanDown ^ 2)) = q11EdgeS005G035082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F03AtanDown ^ 2) 3 q11EdgeS005G035082F03AtanP3 q11EdgeS005G035082F03AtanP4 q11EdgeS005G035082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b3da955378cf388f : q11EdgeS005G035082F03AtanP5 = N3.frac (13068617905665295485064164839990942389904789069980939896462819402966150466242712169621744264054203033447265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanP5_exact : (q11EdgeS005G035082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G035082F03AtanP5 = N3.frac (13068617905665295485064164839990942389904789069980939896462819402966150466242712169621744264054203033447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3da955378cf388f
  have hBridge2 : q11EdgeS005G035082F03AtanP4 = N3.frac (1963286717293585591812236830001868522278372424972332211028364909765565795532379150390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea39ca0e4fd00a67
  have hBridge3 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge10 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1963286717293585591812236830001868522278372424972332211028364909765565795532379150390625 : Int) * (6656499934803482405625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13068617905665295485064164839990942389904789069980939896462819402966150466242712169621744264054203033447265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F03AtanP4 * (q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (13068617905665295485064164839990942389904789069980939896462819402966150466242712169621744264054203033447265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13068617905665295485064164839990942389904789069980939896462819402966150466242712169621744264054203033447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13068617905665295485064164839990942389904789069980939896462819402966150466242712169621744264054203033447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F03AtanP4 * (q11EdgeS005G035082F03AtanDown ^ 2)) = q11EdgeS005G035082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F03AtanDown ^ 2) 4 q11EdgeS005G035082F03AtanP4 q11EdgeS005G035082F03AtanP5 q11EdgeS005G035082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ecedaf2790c274fa : q11EdgeS005G035082F03AtanP6 = N3.frac (86991254237032662175458012175580635002116496305263534438719216250206584545043851622130547227813823192155139693999350070953369140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanP6_exact : (q11EdgeS005G035082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G035082F03AtanP6 = N3.frac (86991254237032662175458012175580635002116496305263534438719216250206584545043851622130547227813823192155139693999350070953369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ecedaf2790c274fa
  have hBridge2 : q11EdgeS005G035082F03AtanP5 = N3.frac (13068617905665295485064164839990942389904789069980939896462819402966150466242712169621744264054203033447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3da955378cf388f
  have hBridge3 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81587376075 : Int) * (81587376075 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6656499934803482405625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F03AtanDown ^ 2) = (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanDown) := pow_two q11EdgeS005G035082F03AtanDown
  have hBridge10 : (q11EdgeS005G035082F03AtanDown ^ 2) = N3.frac (6656499934803482405625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13068617905665295485064164839990942389904789069980939896462819402966150466242712169621744264054203033447265625 : Int) * (6656499934803482405625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (86991254237032662175458012175580635002116496305263534438719216250206584545043851622130547227813823192155139693999350070953369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F03AtanP5 * (q11EdgeS005G035082F03AtanDown ^ 2)) = N3.frac (86991254237032662175458012175580635002116496305263534438719216250206584545043851622130547227813823192155139693999350070953369140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86991254237032662175458012175580635002116496305263534438719216250206584545043851622130547227813823192155139693999350070953369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (86991254237032662175458012175580635002116496305263534438719216250206584545043851622130547227813823192155139693999350070953369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F03AtanP5 * (q11EdgeS005G035082F03AtanDown ^ 2)) = q11EdgeS005G035082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F03AtanDown ^ 2) 5 q11EdgeS005G035082F03AtanP5 q11EdgeS005G035082F03AtanP6 q11EdgeS005G035082F03AtanP5_exact hBridge19
def q11EdgeS005G035082F03AtanSeries : QI := ⟨((254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825 : Rat) / (1001 * 2 ^ 520)), ((254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G035082F03AtanShifted : QI := ⟨((254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825 : Rat) / (1001 * 2 ^ 520)), ((254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G035082F03AtanPositive : QI := ⟨((490427731968727081145003178147366425806363624571263765960074624506850066486994889072254725412036418087712644919715491834205738187068512099142392250244452019878373531618218673 : Rat) / (95462799072265625 * 2 ^ 520)), ((490427731969025196237645424772038741273904201157013415163854147485513751157481360466314908340085506424106065313461922948146214953228176359650356620701334647944147162313420111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G035082F03AtanValue : QI := ⟨((1645670700839 : Rat) / 1099511627776), ((1645670700841 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5c41e49a7d38da59 : q11EdgeS005G035082F03AtanSeries.lo = N3.frac (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e19447f6698fabd2 : q11EdgeS005G035082F03AtanSeries.hi = N3.frac (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanSeries_exact : atser q11EdgeS005G035082F03AtanRatio = q11EdgeS005G035082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082F03AtanRatio q11EdgeS005G035082F03AtanDown q11EdgeS005G035082F03AtanUp q11EdgeS005G035082F03AtanH0 q11EdgeS005G035082F03AtanP6 q11EdgeS005G035082F03AtanSeries
    q11EdgeS005G035082F03AtanDown_exact q11EdgeS005G035082F03AtanUp_exact q11EdgeS005G035082F03AtanH0_exact q11EdgeS005G035082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F03AtanDown = N3.frac (81587376075) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082F03AtanUp = N3.frac (20396844019) (274877906944) := by simp only [q11EdgeS005G035082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082F03AtanH0 = N3.frac (198469507776798042064283939706671529981125827046899207592549956641656132113834297717582358916793487755155176499012396370577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b9453b923b14c5c
  have hBridge7 : q11EdgeS005G035082F03AtanP6 = N3.frac (86991254237032662175458012175580635002116496305263534438719216250206584545043851622130547227813823192155139693999350070953369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ecedaf2790c274fa
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (81587376075 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G035082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (81587376075 : Int) * (198469507776798042064283939706671529981125827046899207592549956641656132113834297717582358916793487755155176499012396370577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (16192606370405759017222403114430835303065750503170772312472868680747742861601283558117906056730059918590752905007926248773230763745275 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanH0) = N3.frac (16192606370405759017222403114430835303065750503170772312472868680747742861601283558117906056730059918590752905007926248773230763745275) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (81587376075 : Int) * (86991254237032662175458012175580635002116496305263534438719216250206584545043851622130547227813823192155139693999350070953369140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7097388174672721000967520474741026199404987005018883986235498737534855909717775499661263749421195092861918371958485395044450461864471435546875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanP6) = N3.frac (7097388174672721000967520474741026199404987005018883986235498737534855909717775499661263749421195092861918371958485395044450461864471435546875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7097388174672721000967520474741026199404987005018883986235498737534855909717775499661263749421195092861918371958485395044450461864471435546875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7097388174672721000967520474741026199404987005018883986235498737534855909717775499661263749421195092861918371958485395044450461864471435546875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanP6) / (13 : Rat)) = N3.frac (7097388174672721000967520474741026199404987005018883986235498737534855909717775499661263749421195092861918371958485395044450461864471435546875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((16192606370405759017222403114430835303065750503170772312472868680747742861601283558117906056730059918590752905007926248773230763745275 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7097388174672721000967520474741026199404987005018883986235498737534855909717775499661263749421195092861918371958485395044450461864471435546875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanH0) - ((q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanP6) / (13 : Rat))) = N3.frac (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((16192606370405759017222403114430835303065750503170772312472868680747742861601283558117906056730059918590752905007926248773230763745275 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7097388174672721000967520474741026199404987005018883986235498737534855909717775499661263749421195092861918371958485395044450461864471435546875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (254483579064518568834846400248655393081472032166122867230955656091945431842605190425760502903379488812862731942963054547461979569135922186219311421429170248575 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanH0) + ((q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanP6) / (13 : Rat))) = N3.frac (254483579064518568834846400248655393081472032166122867230955656091945431842605190425760502903379488812862731942963054547461979569135922186219311421429170248575) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((20396844019 : Int) * 1099511627776 - (81587376075 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082F03AtanUp - q11EdgeS005G035082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((254483579064518568834846400248655393081472032166122867230955656091945431842605190425760502903379488812862731942963054547461979569135922186219311421429170248575 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanH0) + ((q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G035082F03AtanUp - q11EdgeS005G035082F03AtanDown)) = N3.frac (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G035082F03AtanSeries.lo = N3.frac (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c41e49a7d38da59
  have hBridge52 : q11EdgeS005G035082F03AtanSeries.hi = N3.frac (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e19447f6698fabd2
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanH0) - ((q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanP6) / (13 : Rat))) = q11EdgeS005G035082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanH0) + ((q11EdgeS005G035082F03AtanDown * q11EdgeS005G035082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G035082F03AtanUp - q11EdgeS005G035082F03AtanDown)) = q11EdgeS005G035082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_69039be81058a508 : q11EdgeS005G035082F03AtanShifted.lo = N3.frac (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f743a7446142ab9 : q11EdgeS005G035082F03AtanShifted.hi = N3.frac (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanShifted_exact : atanS q11EdgeS005G035082F03AtanReduced = q11EdgeS005G035082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082F03AtanReduced q11EdgeS005G035082F03AtanRatio q11EdgeS005G035082F03AtanIndex q11EdgeS005G035082F03AtanSeries q11EdgeS005G035082F03AtanShifted
    q11EdgeS005G035082F03AtanIndex_exact q11EdgeS005G035082F03AtanRatio_exact q11EdgeS005G035082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F03AtanSeries.lo = N3.frac (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c41e49a7d38da59
  have hBridge5 : q11EdgeS005G035082F03AtanSeries.hi = N3.frac (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e19447f6698fabd2
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G035082F03AtanSeries.lo) = N3.frac (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G035082F03AtanSeries.hi) = N3.frac (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G035082F03AtanShifted.lo = N3.frac (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69039be81058a508
  have hBridge17 : q11EdgeS005G035082F03AtanShifted.hi = N3.frac (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f743a7446142ab9
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G035082F03AtanSeries.lo) = q11EdgeS005G035082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G035082F03AtanSeries.hi) = q11EdgeS005G035082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G035082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_810df7423080506a : q11EdgeS005G035082F03AtanPositive.lo = N3.frac (490427731968727081145003178147366425806363624571263765960074624506850066486994889072254725412036418087712644919715491834205738187068512099142392250244452019878373531618218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b046246512e61024 : q11EdgeS005G035082F03AtanPositive.hi = N3.frac (490427731969025196237645424772038741273904201157013415163854147485513751157481360466314908340085506424106065313461922948146214953228176359650356620701334647944147162313420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F03AtanPositive_exact : atanP q11EdgeS005G035082F03AtanMagnitude = q11EdgeS005G035082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082F03AtanMagnitude q11EdgeS005G035082F03AtanReduced q11EdgeS005G035082F03AtanShifted q11EdgeS005G035082F03AtanPositive
    q11EdgeS005G035082F03AtanReduced_exact q11EdgeS005G035082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F03AtanMagnitude = N3.frac (869638977670924768269) (64530070013750000000) := by simp only [q11EdgeS005G035082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 64530070013750000000 < (869638977670924768269 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082F03AtanShifted.lo = N3.frac (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69039be81058a508
  have hBridge24 : q11EdgeS005G035082F03AtanShifted.hi = N3.frac (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f743a7446142ab9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (254483579067643439133712708472268371908494991638177213971763292213955447959190187536319088289119915222029287406094041305514507598654265609874278995020766714751 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (490427731968727081145003178147366425806363624571263765960074624506850066486994889072254725412036418087712644919715491834205738187068512099142392250244452019878373531618218673 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082F03AtanShifted.hi) = N3.frac (490427731968727081145003178147366425806363624571263765960074624506850066486994889072254725412036418087712644919715491834205738187068512099142392250244452019878373531618218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (254483579064517475837067500649621244083318922048088158862956883183811551575799610057950406365952540978245321078918753812032697962385085340848184292828096029825 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (490427731969025196237645424772038741273904201157013415163854147485513751157481360466314908340085506424106065313461922948146214953228176359650356620701334647944147162313420111 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082F03AtanShifted.lo) = N3.frac (490427731969025196237645424772038741273904201157013415163854147485513751157481360466314908340085506424106065313461922948146214953228176359650356620701334647944147162313420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082F03AtanPositive.lo = N3.frac (490427731968727081145003178147366425806363624571263765960074624506850066486994889072254725412036418087712644919715491834205738187068512099142392250244452019878373531618218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_810df7423080506a
  have hBridge46 : q11EdgeS005G035082F03AtanPositive.hi = N3.frac (490427731969025196237645424772038741273904201157013415163854147485513751157481360466314908340085506424106065313461922948146214953228176359650356620701334647944147162313420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b046246512e61024
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (490427731968727081145003178147366425806363624571263765960074624506850066486994889072254725412036418087712644919715491834205738187068512099142392250244452019878373531618218673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (490427731968727081145003178147366425806363624571263765960074624506850066486994889072254725412036418087712644919715491834205738187068512099142392250244452019878373531618218673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082F03AtanShifted.hi) = q11EdgeS005G035082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (490427731969025196237645424772038741273904201157013415163854147485513751157481360466314908340085506424106065313461922948146214953228176359650356620701334647944147162313420111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (490427731969025196237645424772038741273904201157013415163854147485513751157481360466314908340085506424106065313461922948146214953228176359650356620701334647944147162313420111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082F03AtanShifted.lo) = q11EdgeS005G035082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082F03AtanValue_exact : atanI q11EdgeS005G035082F03AtanArgument = q11EdgeS005G035082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082F03AtanArgument q11EdgeS005G035082F03AtanMagnitude q11EdgeS005G035082F03AtanPositive q11EdgeS005G035082F03AtanValue
    q11EdgeS005G035082F03AtanMagnitude_exact q11EdgeS005G035082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F03AtanArgument = N3.frac (869638977670924768269) (64530070013750000000) := by simp only [q11EdgeS005G035082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 64530070013750000000 ≤ (869638977670924768269 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G035082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082F03AtanPositive.lo = N3.frac (490427731968727081145003178147366425806363624571263765960074624506850066486994889072254725412036418087712644919715491834205738187068512099142392250244452019878373531618218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_810df7423080506a
  have hBridge10 : q11EdgeS005G035082F03AtanPositive.hi = N3.frac (490427731969025196237645424772038741273904201157013415163854147485513751157481360466314908340085506424106065313461922948146214953228176359650356620701334647944147162313420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b046246512e61024
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1645670700839 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (490427731968727081145003178147366425806363624571263765960074624506850066486994889072254725412036418087712644919715491834205738187068512099142392250244452019878373531618218673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 220917857703011845636054764095034248989951001875894366196814516944565648062155202618771472339806738073369868217589132414507409463203972690958026307886544888901416527748661248 rfl
  have hInt13 : (490427731968727081145003178147366425806363624571263765960074624506850066486994889072254725412036418087712644919715491834205738187068512099142392250244452019878373531618218673 : Int) * 1099511627776 < ((1645670700839 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 106748542147391955552265524557408426146934866933016419230462949001857344957952720325043863902016268057433888863579630693515237917039155153680159303809992711098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS005G035082F03AtanPositive.lo) = N3.frac (1645670700839) 1099511627776 := root129_rdn_cert (1645670700839 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1645670700841 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (490427731969025196237645424772038741273904201157013415163854147485513751157481360466314908340085506424106065313461922948146214953228176359650356620701334647944147162313420111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 221032468628277671566833777761113426980254374335589222456841100302701003311618948602535140878729250206979436215766904040205725467724062419577943903365554367319828135344603135 rfl
  have hInt17 : (490427731969025196237645424772038741273904201157013415163854147485513751157481360466314908340085506424106065313461922948146214953228176359650356620701334647944147162313420111 : Int) * 1099511627776 ≤ (1645670700841 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106633931222126129621486510891329248156631494473321562970436365643721989708488974341280195363093755923824320865401859067816921912519065425060241708330983232680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS005G035082F03AtanPositive.hi) = N3.frac (1645670700841) 1099511627776 := root129_rup_cert (1645670700841 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G035082F03AtanValue.lo = N3.frac (1645670700839) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G035082F03AtanValue.hi = N3.frac (1645670700841) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1645670700839 : Int) * 1099511627776 = (1645670700839 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G035082F03AtanPositive.lo) = q11EdgeS005G035082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1645670700841 : Int) * 1099511627776 = (1645670700841 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G035082F03AtanPositive.hi) = q11EdgeS005G035082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G035082F03 : EV := ⟨⟨((1233910716941 : Rat) / 1099511627776), ((616955358709 : Rat) / 549755813888)⟩, ⟨((2684733874857 : Rat) / 2199023255552), ((1342366937569 : Rat) / 1099511627776)⟩, ⟨((1645670700839 : Rat) / 1099511627776), ((1645670700841 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G035082F03AtU_exact : edge q11EdgeS005G035082F03U q11EdgeS005G035082Y = q11EdgeS005G035082F03 := by
  refine q11Edge082_exact q11EdgeS005G035082F03U q11EdgeS005G035082Y q11EdgeS005G035082F03LogArgument q11EdgeS005G035082F03AtanArgument q11EdgeS005G035082F03LogValue q11EdgeS005G035082F03AtanValue q11EdgeS005G035082F03
    q11EdgeS005G035082F03LogArgument_exact q11EdgeS005G035082F03AtanArgument_exact q11EdgeS005G035082F03LogValue_exact q11EdgeS005G035082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F03U = N3.frac (869638977670924768269) (257224193286442405000) := by simp only [q11EdgeS005G035082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 257224193286442405000 ≤ (869638977670924768269 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G035082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082F03LogValue.lo = N3.frac (2684733874857) (1099511627776) := by simp only [q11EdgeS005G035082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082F03LogValue.hi = N3.frac (1342366937569) (549755813888) := by simp only [q11EdgeS005G035082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2684733874857 : Int) * (2199023255552 : Int) = (2684733874857 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.lo) = N3.frac (2684733874857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1342366937569 : Int) * (1099511627776 : Int) = (1342366937569 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.hi) = N3.frac (1342366937569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082F03AtanValue.lo = N3.frac (1645670700839) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082F03AtanValue.hi = N3.frac (1645670700841) (1099511627776) := by simp only [q11EdgeS005G035082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2684733874857 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (485710619305 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.lo) - (1 : Rat)) = N3.frac (485710619305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (113128396585497895901448896512000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (869638977670924768269 : Int) * (485710619305 : Int) * (113128396585497895901448896512000 : Int) = (84478577283262387137599920566609 : Int) * 257224193286442405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.lo) - (1 : Rat))) = N3.frac (84478577283262387137599920566609) (113128396585497895901448896512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (1645670700839 : Int) * (3535262393296809246920278016 : Int) = (1327440569308971260831703125 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082F03AtanValue.lo) = N3.frac (1327440569308971260831703125) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (113128396585497895901448896512000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (113128396585497895901448896512000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((84478577283262387137599920566609 : Int) * 3535262393296809246920278016 + (1327440569308971260831703125 : Int) * 113128396585497895901448896512000) * (113128396585497895901448896512000 : Int) = (126956675501149467484214420566609 : Int) * 113128396585497895901448896512000 * 3535262393296809246920278016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F03AtanValue.lo)) = N3.frac (126956675501149467484214420566609) (113128396585497895901448896512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1342366937569 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (242855309793 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.hi) - (1 : Rat)) = N3.frac (242855309793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (869638977670924768269 : Int) * (242855309793 : Int) * (282820991463744739753622241280000 : Int) = (211196443330340244206764731358317 : Int) * 257224193286442405000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.hi) - (1 : Rat))) = N3.frac (211196443330340244206764731358317) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (1645670700841 : Int) * (3535262393296809246920278016 : Int) = (1327440569310584512582046875 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082F03AtanValue.hi) = N3.frac (1327440569310584512582046875) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((211196443330340244206764731358317 : Int) * 3535262393296809246920278016 + (1327440569310584512582046875 : Int) * 282820991463744739753622241280000) * (282820991463744739753622241280000 : Int) = (317391688875187005213328481358317 : Int) * 282820991463744739753622241280000 * 3535262393296809246920278016 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F03AtanValue.hi)) = N3.frac (317391688875187005213328481358317) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (113128396585497895901448896512000 : Nat) := by decide +kernel
  have hInt79 : (1233910716941 : Int) * 113128396585497895901448896512000 ≤ (126956675501149467484214420566609 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (126956675501149467484214420566609 : Int) * 1099511627776 < ((1233910716941 : Int)+1) * 113128396585497895901448896512000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F03AtanValue.lo))) = N3.frac (1233910716941) 1099511627776 := root129_rdn_cert (1233910716941 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (282820991463744739753622241280000 : Nat) := by decide +kernel
  have hInt83 : ((1233910717418 : Int)-1) * 282820991463744739753622241280000 < (317391688875187005213328481358317 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (317391688875187005213328481358317 : Int) * 1099511627776 ≤ (1233910717418 : Int) * 282820991463744739753622241280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F03AtanValue.hi))) = N3.frac (1233910717418) 1099511627776 := root129_rup_cert (1233910717418 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082F03.g.lo = N3.frac (1233910716941) (1099511627776) := by simp only [q11EdgeS005G035082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1233910716941 : Int) * 1099511627776 = (1233910716941 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F03AtanValue.lo))) = q11EdgeS005G035082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082F03.g.hi = N3.frac (616955358709) (549755813888) := by simp only [q11EdgeS005G035082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1233910717418 : Int) * 549755813888 = (616955358709 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F03AtanValue.hi))) = q11EdgeS005G035082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082F03.l.lo = N3.frac (2684733874857) (2199023255552) := by simp only [q11EdgeS005G035082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2684733874857 : Int) * 2199023255552 = (2684733874857 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.lo) = q11EdgeS005G035082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082F03.l.hi = N3.frac (1342366937569) (1099511627776) := by simp only [q11EdgeS005G035082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1342366937569 : Int) * 1099511627776 = (1342366937569 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F03LogValue.hi) = q11EdgeS005G035082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082F03.a.lo = N3.frac (1645670700839) (1099511627776) := by simp only [q11EdgeS005G035082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1645670700839 : Int) * 1099511627776 = (1645670700839 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082F03AtanValue.lo = q11EdgeS005G035082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082F03.a.hi = N3.frac (1645670700841) (1099511627776) := by simp only [q11EdgeS005G035082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1645670700841 : Int) * 1099511627776 = (1645670700841 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082F03AtanValue.hi = q11EdgeS005G035082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082F03_exact : edge (q11EdgeS005G035082X + frequencyEdge 3) q11EdgeS005G035082Y = q11EdgeS005G035082F03 := by
  rw [q11EdgeS005G035082F03U_exact]
  exact q11EdgeS005G035082F03AtU_exact

end Li2Lean.P0.Q11Data
end
