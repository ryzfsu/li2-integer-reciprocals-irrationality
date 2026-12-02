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

def q11EdgeS005G035082P06U : Rat := ((-287869892118066054231 : Rat) / 257224193286442405000)
def q11EdgeS005G035082P06LogArgument : Rat := ((87033204724046465499816881765677433001361 : Rat) / 66164285611861082016257581382184025000000)
def q11EdgeS005G035082P06AtanArgument : Rat := ((-287869892118066054231 : Rat) / 64530070013750000000)
theorem q11EdgeS005G035082P06U_exact : q11EdgeS005G035082X - pinnedEdge 6 = q11EdgeS005G035082P06U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 32 - (32 : Int) * 257224193286442405000) * (257224193286442405000 : Int) = (-287869892118066054231 : Int) * 257224193286442405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X - pinnedEdge 6) = N3.frac (-287869892118066054231) (257224193286442405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082P06U = N3.frac (-287869892118066054231) (257224193286442405000) := by simp only [q11EdgeS005G035082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-287869892118066054231 : Int) * 257224193286442405000 = (-287869892118066054231 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X - pinnedEdge 6) = q11EdgeS005G035082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082P06LogArgument_exact : q11EdgeS005G035082P06U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082P06LogArgument := by
  have hBridge1 : q11EdgeS005G035082P06U = N3.frac (-287869892118066054231) (257224193286442405000) := by simp only [q11EdgeS005G035082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-287869892118066054231 : Int) * (-287869892118066054231 : Int) * (66164285611861082016257581382184025000000 : Int) = (82869074788066988574627819265677433001361 : Int) * 257224193286442405000 * 257224193286442405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P06U * q11EdgeS005G035082P06U) = N3.frac (82869074788066988574627819265677433001361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06U ^ 2) = (q11EdgeS005G035082P06U * q11EdgeS005G035082P06U) := pow_two q11EdgeS005G035082P06U
  have hBridge8 : (q11EdgeS005G035082P06U ^ 2) = N3.frac (82869074788066988574627819265677433001361) (66164285611861082016257581382184025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((82869074788066988574627819265677433001361 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 66164285611861082016257581382184025000000) * (66164285611861082016257581382184025000000 : Int) = (87033204724046465499816881765677433001361 : Int) * 66164285611861082016257581382184025000000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082P06U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (87033204724046465499816881765677433001361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082P06LogArgument = N3.frac (87033204724046465499816881765677433001361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (87033204724046465499816881765677433001361 : Int) * 66164285611861082016257581382184025000000 = (87033204724046465499816881765677433001361 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082P06U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082P06AtanArgument_exact : q11EdgeS005G035082P06U / q11EdgeS005G035082Y = q11EdgeS005G035082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G035082P06U = N3.frac (-287869892118066054231) (257224193286442405000) := by simp only [q11EdgeS005G035082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-287869892118066054231 : Int) * 51444838657288481 * (64530070013750000000 : Int) = (-287869892118066054231 : Int) * 257224193286442405000 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P06U / q11EdgeS005G035082Y) = N3.frac (-287869892118066054231) (64530070013750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082P06AtanArgument = N3.frac (-287869892118066054231) (64530070013750000000) := by simp only [q11EdgeS005G035082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-287869892118066054231 : Int) * 64530070013750000000 = (-287869892118066054231 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P06U / q11EdgeS005G035082Y) = q11EdgeS005G035082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082P06LogK : Int := 0
def q11EdgeS005G035082P06LogDown : Rat := ((723154642355 : Rat) / 549755813888)
def q11EdgeS005G035082P06LogUp : Rat := ((1446309284711 : Rat) / 1099511627776)
def q11EdgeS005G035082P06LogY : Rat := ((173398828467 : Rat) / 1272910456243)
theorem q11EdgeS005G035082P06LogK_exact : logRed q11EdgeS005G035082P06LogArgument = q11EdgeS005G035082P06LogK := by
  have hBridge1 : q11EdgeS005G035082P06LogArgument = N3.frac (87033204724046465499816881765677433001361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66164285611861082016257581382184025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (27545851397314363547979427445716591952241 : Int) * 87033204724046465499816881765677433001361 + (-36234105783662337279499653540272632156760 : Int) * 66164285611861082016257581382184025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082P06LogArgument.num = (87033204724046465499816881765677433001361 : Int) ∧ q11EdgeS005G035082P06LogArgument.den = (66164285611861082016257581382184025000000 : Nat) := N3.canonical hInt2 (27545851397314363547979427445716591952241) (-36234105783662337279499653540272632156760) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 87033204724046465499816881765677433001361 := by decide +kernel
  have hInt6 : (87033204724046465499816881765677433001361 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 87033204724046465499816881765677433001361 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 66164285611861082016257581382184025000000 := by decide +kernel
  have hInt9 : (66164285611861082016257581382184025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 66164285611861082016257581382184025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (87033204724046465499816881765677433001361 : Int) * 1 * (66164285611861082016257581382184025000000 : Int) = (87033204724046465499816881765677433001361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P06LogArgument / pow2z (0 : Int)) = N3.frac (87033204724046465499816881765677433001361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (87033204724046465499816881765677433001361 : Int) * 3 ≤ (4 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G035082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 66164285611861082016257581382184025000000 ≤ (87033204724046465499816881765677433001361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 87033204724046465499816881765677433001361 : Int) - (Nat.log2 66164285611861082016257581382184025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G035082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G035082P06LogDown_exact : rdn (q11EdgeS005G035082P06LogArgument / pow2z q11EdgeS005G035082P06LogK) = q11EdgeS005G035082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G035082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G035082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P06LogArgument = N3.frac (87033204724046465499816881765677433001361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (87033204724046465499816881765677433001361 : Int) * 1 * (66164285611861082016257581382184025000000 : Int) = (87033204724046465499816881765677433001361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P06LogArgument / pow2z q11EdgeS005G035082P06LogK) = N3.frac (87033204724046465499816881765677433001361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66164285611861082016257581382184025000000 : Nat) := by decide +kernel
  have hInt17 : (1446309284710 : Int) * 66164285611861082016257581382184025000000 ≤ (87033204724046465499816881765677433001361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (87033204724046465499816881765677433001361 : Int) * 1099511627776 < ((1446309284710 : Int)+1) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G035082P06LogArgument / pow2z q11EdgeS005G035082P06LogK)) = N3.frac (1446309284710) 1099511627776 := root129_rdn_cert (1446309284710 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082P06LogDown = N3.frac (723154642355) (549755813888) := by simp only [q11EdgeS005G035082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1446309284710 : Int) * 549755813888 = (723154642355 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G035082P06LogArgument / pow2z q11EdgeS005G035082P06LogK)) = q11EdgeS005G035082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082P06LogUp_exact : rup (q11EdgeS005G035082P06LogArgument / pow2z q11EdgeS005G035082P06LogK) = q11EdgeS005G035082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G035082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G035082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P06LogArgument = N3.frac (87033204724046465499816881765677433001361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (87033204724046465499816881765677433001361 : Int) * 1 * (66164285611861082016257581382184025000000 : Int) = (87033204724046465499816881765677433001361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P06LogArgument / pow2z q11EdgeS005G035082P06LogK) = N3.frac (87033204724046465499816881765677433001361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66164285611861082016257581382184025000000 : Nat) := by decide +kernel
  have hInt17 : ((1446309284711 : Int)-1) * 66164285611861082016257581382184025000000 < (87033204724046465499816881765677433001361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (87033204724046465499816881765677433001361 : Int) * 1099511627776 ≤ (1446309284711 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G035082P06LogArgument / pow2z q11EdgeS005G035082P06LogK)) = N3.frac (1446309284711) 1099511627776 := root129_rup_cert (1446309284711 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082P06LogUp = N3.frac (1446309284711) (1099511627776) := by simp only [q11EdgeS005G035082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1446309284711 : Int) * 1099511627776 = (1446309284711 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G035082P06LogArgument / pow2z q11EdgeS005G035082P06LogK)) = q11EdgeS005G035082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082P06LogY_exact : logCoordinate q11EdgeS005G035082P06LogDown = q11EdgeS005G035082P06LogY := by
  have hBridge1 : q11EdgeS005G035082P06LogDown = N3.frac (723154642355) (549755813888) := by simp only [q11EdgeS005G035082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((723154642355 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (173398828467 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082P06LogDown - (1 : Rat)) = N3.frac (173398828467) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((723154642355 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1272910456243 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P06LogDown + (1 : Rat)) = N3.frac (1272910456243) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173398828467 : Int) * 549755813888 * (1272910456243 : Int) = (173398828467 : Int) * 549755813888 * (1272910456243 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082P06LogDown - (1 : Rat)) / (q11EdgeS005G035082P06LogDown + (1 : Rat))) = N3.frac (173398828467) (1272910456243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082P06LogDown = ((q11EdgeS005G035082P06LogDown - (1 : Rat)) / (q11EdgeS005G035082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082P06LogDown = N3.frac (173398828467) (1272910456243) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (173398828467 : Int) * 1272910456243 = (173398828467 : Int) * 1272910456243 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082P06LogDown = q11EdgeS005G035082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082P06LogH0 : Rat := ((4326607028374385269740013146943485672491441514694222509709458777707353492552890457020472753878899807230237437067218389079148 : Rat) / 4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865)
def q11EdgeS005G035082P06LogH1 : Rat := ((2683592369047868548841346574012896807088169329230073565640136771557775546289909057532905070624795841 : Rat) / 7960948530620130685532826449453651103284006002109907058756179108196088499314588670654291440774845155)
def q11EdgeS005G035082P06LogH2 : Rat := ((331955363719568190355658337291879165078126831457939551573884783485593327968 : Rat) / 1637750925111063428257773948394527484593001940411687231821177980609434919865)
def q11EdgeS005G035082P06LogH3 : Rat := ((29302266116025369138061423519140305449648813476391 : Rat) / 202153907845441705473188880177767616640436900734877)
def q11EdgeS005G035082P06LogH4 : Rat := ((18093915709163939400556340 : Rat) / 160409801931663479349829851)
def q11EdgeS005G035082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P06LogP1 : Rat := ((30067153713728089570089 : Rat) / 1620301029612762417675049)
def q11EdgeS005G035082P06LogP2 : Rat := ((904033732444952848410926214602986384843467921 : Rat) / 2625375426564177993158297145165813203122557152401)
def q11EdgeS005G035082P06LogP3 : Rat := ((27181721195817730135810306053426604156335311935447741537160752614969 : Rat) / 4253898506781982930539672593232538921020784260809577225509553196388142649)
def q11EdgeS005G035082P06LogP4 : Rat := ((817276989398352592423902828037338042850233397218412136089317107120556988119013461756062241 : Rat) / 6892596130407039554573875713812684937908230304857062388533488405364578787285358156410641940064801)
def q11EdgeS005G035082P06LogP5 : Rat := ((24573192866933189637236204335756807086233764943350975423976235817594764838179691990709567501879025833039215909449 : Rat) / 11168080606803468248045657352119236049874508005074563166504882411952824678219855815902564560448596124822753028382820850249)
def q11EdgeS005G035082P06LogP6 : Rat := ((738845967167166853154359131678737798728845588284315766048939119122239686373021425952706839613592251637190204324861819937925371562870961 : Rat) / 18095652506001984076491927339817500465118936745496426168520433651055447705611183173848148374385390947883953844171039037312511120754367123972737201)
theorem q11EdgeS005G035082P06LogH6_exact : hsum (q11EdgeS005G035082P06LogY ^ 2) 6 0 = q11EdgeS005G035082P06LogH6 := by
  have hBridge1 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge8 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082P06LogH5_exact : hsum (q11EdgeS005G035082P06LogY ^ 2) 5 1 = q11EdgeS005G035082P06LogH5 := by
  have hBridge1 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge8 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30067153713728089570089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1620301029612762417675049 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH6)) = q11EdgeS005G035082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P06LogY ^ 2) 5 0 q11EdgeS005G035082P06LogH6 q11EdgeS005G035082P06LogH5 q11EdgeS005G035082P06LogH6_exact hBridge32
theorem q11EdgeS005G035082P06LogH4_exact : hsum (q11EdgeS005G035082P06LogY ^ 2) 4 2 = q11EdgeS005G035082P06LogH4 := by
  have hBridge1 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge8 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P06LogH4 = N3.frac (18093915709163939400556340) (160409801931663479349829851) := by simp only [q11EdgeS005G035082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17823311325740386594425539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30067153713728089570089 : Int) * (1 : Int) * (17823311325740386594425539 : Int) = (30067153713728089570089 : Int) * 1620301029612762417675049 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH5) = N3.frac (30067153713728089570089) (17823311325740386594425539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17823311325740386594425539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (160409801931663479349829851 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17823311325740386594425539 + (30067153713728089570089 : Int) * 9) * (160409801931663479349829851 : Int) = (18093915709163939400556340 : Int) * 9 * 17823311325740386594425539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH5)) = N3.frac (18093915709163939400556340) (160409801931663479349829851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160409801931663479349829851 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (160409801931663479349829851 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18093915709163939400556340 : Int) * 160409801931663479349829851 = (18093915709163939400556340 : Int) * 160409801931663479349829851 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH5)) = q11EdgeS005G035082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P06LogY ^ 2) 4 1 q11EdgeS005G035082P06LogH5 q11EdgeS005G035082P06LogH4 q11EdgeS005G035082P06LogH5_exact hBridge32
theorem q11EdgeS005G035082P06LogH3_exact : hsum (q11EdgeS005G035082P06LogY ^ 2) 3 3 = q11EdgeS005G035082P06LogH3 := by
  have hBridge1 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge8 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P06LogH3 = N3.frac (29302266116025369138061423519140305449648813476391) (202153907845441705473188880177767616640436900734877) := by simp only [q11EdgeS005G035082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P06LogH4 = N3.frac (18093915709163939400556340) (160409801931663479349829851) := by simp only [q11EdgeS005G035082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (160409801931663479349829851 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28879129692205957924741268596823945234348128676411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30067153713728089570089 : Int) * (18093915709163939400556340 : Int) * (28879129692205957924741268596823945234348128676411 : Int) = (60448060545630173331450703188051459328669257140 : Int) * 1620301029612762417675049 * 160409801931663479349829851 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH4) = N3.frac (60448060545630173331450703188051459328669257140) (28879129692205957924741268596823945234348128676411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28879129692205957924741268596823945234348128676411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (202153907845441705473188880177767616640436900734877 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 28879129692205957924741268596823945234348128676411 + (60448060545630173331450703188051459328669257140 : Int) * 7) * (202153907845441705473188880177767616640436900734877 : Int) = (29302266116025369138061423519140305449648813476391 : Int) * 7 * 28879129692205957924741268596823945234348128676411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH4)) = N3.frac (29302266116025369138061423519140305449648813476391) (202153907845441705473188880177767616640436900734877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202153907845441705473188880177767616640436900734877 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (202153907845441705473188880177767616640436900734877 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29302266116025369138061423519140305449648813476391 : Int) * 202153907845441705473188880177767616640436900734877 = (29302266116025369138061423519140305449648813476391 : Int) * 202153907845441705473188880177767616640436900734877 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH4)) = q11EdgeS005G035082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P06LogY ^ 2) 3 2 q11EdgeS005G035082P06LogH4 q11EdgeS005G035082P06LogH3 q11EdgeS005G035082P06LogH4_exact hBridge32
theorem q11EdgeS005G035082P06LogH2_exact : hsum (q11EdgeS005G035082P06LogY ^ 2) 2 4 = q11EdgeS005G035082P06LogH2 := by
  have hBridge1 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge8 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P06LogH2 = N3.frac (331955363719568190355658337291879165078126831457939551573884783485593327968) (1637750925111063428257773948394527484593001940411687231821177980609434919865) := by simp only [q11EdgeS005G035082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P06LogH3 = N3.frac (29302266116025369138061423519140305449648813476391) (202153907845441705473188880177767616640436900734877) := by simp only [q11EdgeS005G035082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (202153907845441705473188880177767616640436900734877 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (327550185022212685651554789678905496918600388082337446364235596121886983973 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30067153713728089570089 : Int) * (29302266116025369138061423519140305449648813476391 : Int) * (327550185022212685651554789678905496918600388082337446364235596121886983973 : Int) = (881035739471100940820709522594733631905288675120421041929837472741268799 : Int) * 1620301029612762417675049 * 202153907845441705473188880177767616640436900734877 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH3) = N3.frac (881035739471100940820709522594733631905288675120421041929837472741268799) (327550185022212685651554789678905496918600388082337446364235596121886983973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (327550185022212685651554789678905496918600388082337446364235596121886983973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1637750925111063428257773948394527484593001940411687231821177980609434919865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 327550185022212685651554789678905496918600388082337446364235596121886983973 + (881035739471100940820709522594733631905288675120421041929837472741268799 : Int) * 5) * (1637750925111063428257773948394527484593001940411687231821177980609434919865 : Int) = (331955363719568190355658337291879165078126831457939551573884783485593327968 : Int) * 5 * 327550185022212685651554789678905496918600388082337446364235596121886983973 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH3)) = N3.frac (331955363719568190355658337291879165078126831457939551573884783485593327968) (1637750925111063428257773948394527484593001940411687231821177980609434919865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1637750925111063428257773948394527484593001940411687231821177980609434919865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1637750925111063428257773948394527484593001940411687231821177980609434919865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (331955363719568190355658337291879165078126831457939551573884783485593327968 : Int) * 1637750925111063428257773948394527484593001940411687231821177980609434919865 = (331955363719568190355658337291879165078126831457939551573884783485593327968 : Int) * 1637750925111063428257773948394527484593001940411687231821177980609434919865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH3)) = q11EdgeS005G035082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P06LogY ^ 2) 2 3 q11EdgeS005G035082P06LogH3 q11EdgeS005G035082P06LogH2 q11EdgeS005G035082P06LogH3_exact hBridge32
theorem q11EdgeS005G035082P06LogH1_exact : hsum (q11EdgeS005G035082P06LogY ^ 2) 1 5 = q11EdgeS005G035082P06LogH1 := by
  have hBridge1 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge8 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P06LogH1 = N3.frac (2683592369047868548841346574012896807088169329230073565640136771557775546289909057532905070624795841) (7960948530620130685532826449453651103284006002109907058756179108196088499314588670654291440774845155) := by simp only [q11EdgeS005G035082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P06LogH2 = N3.frac (331955363719568190355658337291879165078126831457939551573884783485593327968) (1637750925111063428257773948394527484593001940411687231821177980609434919865) := by simp only [q11EdgeS005G035082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1637750925111063428257773948394527484593001940411687231821177980609434919865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2653649510206710228510942149817883701094668667369969019585393036065362833104862890218097146924948385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30067153713728089570089 : Int) * (331955363719568190355658337291879165078126831457939551573884783485593327968 : Int) * (2653649510206710228510942149817883701094668667369969019585393036065362833104862890218097146924948385 : Int) = (9980952947052773443468141398337701997833553953368182018247911830804237728348722438269307899949152 : Int) * 1620301029612762417675049 * 1637750925111063428257773948394527484593001940411687231821177980609434919865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH2) = N3.frac (9980952947052773443468141398337701997833553953368182018247911830804237728348722438269307899949152) (2653649510206710228510942149817883701094668667369969019585393036065362833104862890218097146924948385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2653649510206710228510942149817883701094668667369969019585393036065362833104862890218097146924948385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7960948530620130685532826449453651103284006002109907058756179108196088499314588670654291440774845155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2653649510206710228510942149817883701094668667369969019585393036065362833104862890218097146924948385 + (9980952947052773443468141398337701997833553953368182018247911830804237728348722438269307899949152 : Int) * 3) * (7960948530620130685532826449453651103284006002109907058756179108196088499314588670654291440774845155 : Int) = (2683592369047868548841346574012896807088169329230073565640136771557775546289909057532905070624795841 : Int) * 3 * 2653649510206710228510942149817883701094668667369969019585393036065362833104862890218097146924948385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH2)) = N3.frac (2683592369047868548841346574012896807088169329230073565640136771557775546289909057532905070624795841) (7960948530620130685532826449453651103284006002109907058756179108196088499314588670654291440774845155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7960948530620130685532826449453651103284006002109907058756179108196088499314588670654291440774845155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7960948530620130685532826449453651103284006002109907058756179108196088499314588670654291440774845155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2683592369047868548841346574012896807088169329230073565640136771557775546289909057532905070624795841 : Int) * 7960948530620130685532826449453651103284006002109907058756179108196088499314588670654291440774845155 = (2683592369047868548841346574012896807088169329230073565640136771557775546289909057532905070624795841 : Int) * 7960948530620130685532826449453651103284006002109907058756179108196088499314588670654291440774845155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH2)) = q11EdgeS005G035082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P06LogY ^ 2) 1 4 q11EdgeS005G035082P06LogH2 q11EdgeS005G035082P06LogH1 q11EdgeS005G035082P06LogH2_exact hBridge32
theorem q11EdgeS005G035082P06LogH0_exact : hsum (q11EdgeS005G035082P06LogY ^ 2) 0 6 = q11EdgeS005G035082P06LogH0 := by
  have hBridge1 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge8 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P06LogH0 = N3.frac (4326607028374385269740013146943485672491441514694222509709458777707353492552890457020472753878899807230237437067218389079148) (4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865) := by simp only [q11EdgeS005G035082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P06LogH1 = N3.frac (2683592369047868548841346574012896807088169329230073565640136771557775546289909057532905070624795841) (7960948530620130685532826449453651103284006002109907058756179108196088499314588670654291440774845155) := by simp only [q11EdgeS005G035082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7960948530620130685532826449453651103284006002109907058756179108196088499314588670654291440774845155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30067153713728089570089 : Int) * (2683592369047868548841346574012896807088169329230073565640136771557775546289909057532905070624795841 : Int) * (4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 : Int) = (26895994755049994242435066377579793289755932740515690605079049105515991438245967897985398106190299173477521139832361733283 : Int) * 1620301029612762417675049 * 7960948530620130685532826449453651103284006002109907058756179108196088499314588670654291440774845155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH1) = N3.frac (26895994755049994242435066377579793289755932740515690605079049105515991438245967897985398106190299173477521139832361733283) (4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 + (26895994755049994242435066377579793289755932740515690605079049105515991438245967897985398106190299173477521139832361733283 : Int) * 1) * (4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 : Int) = (4326607028374385269740013146943485672491441514694222509709458777707353492552890457020472753878899807230237437067218389079148 : Int) * 1 * 4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH1)) = N3.frac (4326607028374385269740013146943485672491441514694222509709458777707353492552890457020472753878899807230237437067218389079148) (4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4326607028374385269740013146943485672491441514694222509709458777707353492552890457020472753878899807230237437067218389079148 : Int) * 4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 = (4326607028374385269740013146943485672491441514694222509709458777707353492552890457020472753878899807230237437067218389079148 : Int) * 4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P06LogY ^ 2) * q11EdgeS005G035082P06LogH1)) = q11EdgeS005G035082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P06LogY ^ 2) 0 5 q11EdgeS005G035082P06LogH1 q11EdgeS005G035082P06LogH0 q11EdgeS005G035082P06LogH1_exact hBridge32
theorem q11EdgeS005G035082P06LogP0_exact : (q11EdgeS005G035082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P06LogP0 := by
  have hBridge1 : q11EdgeS005G035082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082P06LogP1_exact : (q11EdgeS005G035082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P06LogP1 := by
  have hBridge1 : q11EdgeS005G035082P06LogP1 = N3.frac (30067153713728089570089) (1620301029612762417675049) := by simp only [q11EdgeS005G035082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge10 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (30067153713728089570089 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1 * 1620301029612762417675049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P06LogP0 * (q11EdgeS005G035082P06LogY ^ 2)) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30067153713728089570089 : Int) * 1620301029612762417675049 = (30067153713728089570089 : Int) * 1620301029612762417675049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P06LogP0 * (q11EdgeS005G035082P06LogY ^ 2)) = q11EdgeS005G035082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P06LogY ^ 2) 0 q11EdgeS005G035082P06LogP0 q11EdgeS005G035082P06LogP1 q11EdgeS005G035082P06LogP0_exact hBridge19
theorem q11EdgeS005G035082P06LogP2_exact : (q11EdgeS005G035082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P06LogP2 := by
  have hBridge1 : q11EdgeS005G035082P06LogP2 = N3.frac (904033732444952848410926214602986384843467921) (2625375426564177993158297145165813203122557152401) := by simp only [q11EdgeS005G035082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P06LogP1 = N3.frac (30067153713728089570089) (1620301029612762417675049) := by simp only [q11EdgeS005G035082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge10 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge9.trans hBridge8
  have hInt11 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2625375426564177993158297145165813203122557152401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30067153713728089570089 : Int) * (30067153713728089570089 : Int) * (2625375426564177993158297145165813203122557152401 : Int) = (904033732444952848410926214602986384843467921 : Int) * 1620301029612762417675049 * 1620301029612762417675049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P06LogP1 * (q11EdgeS005G035082P06LogY ^ 2)) = N3.frac (904033732444952848410926214602986384843467921) (2625375426564177993158297145165813203122557152401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2625375426564177993158297145165813203122557152401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2625375426564177993158297145165813203122557152401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (904033732444952848410926214602986384843467921 : Int) * 2625375426564177993158297145165813203122557152401 = (904033732444952848410926214602986384843467921 : Int) * 2625375426564177993158297145165813203122557152401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P06LogP1 * (q11EdgeS005G035082P06LogY ^ 2)) = q11EdgeS005G035082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P06LogY ^ 2) 1 q11EdgeS005G035082P06LogP1 q11EdgeS005G035082P06LogP2 q11EdgeS005G035082P06LogP1_exact hBridge19
theorem q11EdgeS005G035082P06LogP3_exact : (q11EdgeS005G035082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P06LogP3 := by
  have hBridge1 : q11EdgeS005G035082P06LogP3 = N3.frac (27181721195817730135810306053426604156335311935447741537160752614969) (4253898506781982930539672593232538921020784260809577225509553196388142649) := by simp only [q11EdgeS005G035082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P06LogP2 = N3.frac (904033732444952848410926214602986384843467921) (2625375426564177993158297145165813203122557152401) := by simp only [q11EdgeS005G035082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge10 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge9.trans hBridge8
  have hInt11 : (2625375426564177993158297145165813203122557152401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4253898506781982930539672593232538921020784260809577225509553196388142649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (904033732444952848410926214602986384843467921 : Int) * (30067153713728089570089 : Int) * (4253898506781982930539672593232538921020784260809577225509553196388142649 : Int) = (27181721195817730135810306053426604156335311935447741537160752614969 : Int) * 2625375426564177993158297145165813203122557152401 * 1620301029612762417675049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P06LogP2 * (q11EdgeS005G035082P06LogY ^ 2)) = N3.frac (27181721195817730135810306053426604156335311935447741537160752614969) (4253898506781982930539672593232538921020784260809577225509553196388142649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4253898506781982930539672593232538921020784260809577225509553196388142649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4253898506781982930539672593232538921020784260809577225509553196388142649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27181721195817730135810306053426604156335311935447741537160752614969 : Int) * 4253898506781982930539672593232538921020784260809577225509553196388142649 = (27181721195817730135810306053426604156335311935447741537160752614969 : Int) * 4253898506781982930539672593232538921020784260809577225509553196388142649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P06LogP2 * (q11EdgeS005G035082P06LogY ^ 2)) = q11EdgeS005G035082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P06LogY ^ 2) 2 q11EdgeS005G035082P06LogP2 q11EdgeS005G035082P06LogP3 q11EdgeS005G035082P06LogP2_exact hBridge19
theorem q11EdgeS005G035082P06LogP4_exact : (q11EdgeS005G035082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P06LogP4 := by
  have hBridge1 : q11EdgeS005G035082P06LogP4 = N3.frac (817276989398352592423902828037338042850233397218412136089317107120556988119013461756062241) (6892596130407039554573875713812684937908230304857062388533488405364578787285358156410641940064801) := by simp only [q11EdgeS005G035082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P06LogP3 = N3.frac (27181721195817730135810306053426604156335311935447741537160752614969) (4253898506781982930539672593232538921020784260809577225509553196388142649) := by simp only [q11EdgeS005G035082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge10 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge9.trans hBridge8
  have hInt11 : (4253898506781982930539672593232538921020784260809577225509553196388142649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6892596130407039554573875713812684937908230304857062388533488405364578787285358156410641940064801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27181721195817730135810306053426604156335311935447741537160752614969 : Int) * (30067153713728089570089 : Int) * (6892596130407039554573875713812684937908230304857062388533488405364578787285358156410641940064801 : Int) = (817276989398352592423902828037338042850233397218412136089317107120556988119013461756062241 : Int) * 4253898506781982930539672593232538921020784260809577225509553196388142649 * 1620301029612762417675049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P06LogP3 * (q11EdgeS005G035082P06LogY ^ 2)) = N3.frac (817276989398352592423902828037338042850233397218412136089317107120556988119013461756062241) (6892596130407039554573875713812684937908230304857062388533488405364578787285358156410641940064801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6892596130407039554573875713812684937908230304857062388533488405364578787285358156410641940064801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6892596130407039554573875713812684937908230304857062388533488405364578787285358156410641940064801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (817276989398352592423902828037338042850233397218412136089317107120556988119013461756062241 : Int) * 6892596130407039554573875713812684937908230304857062388533488405364578787285358156410641940064801 = (817276989398352592423902828037338042850233397218412136089317107120556988119013461756062241 : Int) * 6892596130407039554573875713812684937908230304857062388533488405364578787285358156410641940064801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P06LogP3 * (q11EdgeS005G035082P06LogY ^ 2)) = q11EdgeS005G035082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P06LogY ^ 2) 3 q11EdgeS005G035082P06LogP3 q11EdgeS005G035082P06LogP4 q11EdgeS005G035082P06LogP3_exact hBridge19
theorem q11EdgeS005G035082P06LogP5_exact : (q11EdgeS005G035082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P06LogP5 := by
  have hBridge1 : q11EdgeS005G035082P06LogP5 = N3.frac (24573192866933189637236204335756807086233764943350975423976235817594764838179691990709567501879025833039215909449) (11168080606803468248045657352119236049874508005074563166504882411952824678219855815902564560448596124822753028382820850249) := by simp only [q11EdgeS005G035082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P06LogP4 = N3.frac (817276989398352592423902828037338042850233397218412136089317107120556988119013461756062241) (6892596130407039554573875713812684937908230304857062388533488405364578787285358156410641940064801) := by simp only [q11EdgeS005G035082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge10 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge9.trans hBridge8
  have hInt11 : (6892596130407039554573875713812684937908230304857062388533488405364578787285358156410641940064801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11168080606803468248045657352119236049874508005074563166504882411952824678219855815902564560448596124822753028382820850249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (817276989398352592423902828037338042850233397218412136089317107120556988119013461756062241 : Int) * (30067153713728089570089 : Int) * (11168080606803468248045657352119236049874508005074563166504882411952824678219855815902564560448596124822753028382820850249 : Int) = (24573192866933189637236204335756807086233764943350975423976235817594764838179691990709567501879025833039215909449 : Int) * 6892596130407039554573875713812684937908230304857062388533488405364578787285358156410641940064801 * 1620301029612762417675049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P06LogP4 * (q11EdgeS005G035082P06LogY ^ 2)) = N3.frac (24573192866933189637236204335756807086233764943350975423976235817594764838179691990709567501879025833039215909449) (11168080606803468248045657352119236049874508005074563166504882411952824678219855815902564560448596124822753028382820850249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11168080606803468248045657352119236049874508005074563166504882411952824678219855815902564560448596124822753028382820850249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11168080606803468248045657352119236049874508005074563166504882411952824678219855815902564560448596124822753028382820850249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24573192866933189637236204335756807086233764943350975423976235817594764838179691990709567501879025833039215909449 : Int) * 11168080606803468248045657352119236049874508005074563166504882411952824678219855815902564560448596124822753028382820850249 = (24573192866933189637236204335756807086233764943350975423976235817594764838179691990709567501879025833039215909449 : Int) * 11168080606803468248045657352119236049874508005074563166504882411952824678219855815902564560448596124822753028382820850249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P06LogP4 * (q11EdgeS005G035082P06LogY ^ 2)) = q11EdgeS005G035082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P06LogY ^ 2) 4 q11EdgeS005G035082P06LogP4 q11EdgeS005G035082P06LogP5 q11EdgeS005G035082P06LogP4_exact hBridge19
theorem q11EdgeS005G035082P06LogP6_exact : (q11EdgeS005G035082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P06LogP6 := by
  have hBridge1 : q11EdgeS005G035082P06LogP6 = N3.frac (738845967167166853154359131678737798728845588284315766048939119122239686373021425952706839613592251637190204324861819937925371562870961) (18095652506001984076491927339817500465118936745496426168520433651055447705611183173848148374385390947883953844171039037312511120754367123972737201) := by simp only [q11EdgeS005G035082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P06LogP5 = N3.frac (24573192866933189637236204335756807086233764943350975423976235817594764838179691990709567501879025833039215909449) (11168080606803468248045657352119236049874508005074563166504882411952824678219855815902564560448596124822753028382820850249) := by simp only [q11EdgeS005G035082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge10 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge9.trans hBridge8
  have hInt11 : (11168080606803468248045657352119236049874508005074563166504882411952824678219855815902564560448596124822753028382820850249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18095652506001984076491927339817500465118936745496426168520433651055447705611183173848148374385390947883953844171039037312511120754367123972737201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24573192866933189637236204335756807086233764943350975423976235817594764838179691990709567501879025833039215909449 : Int) * (30067153713728089570089 : Int) * (18095652506001984076491927339817500465118936745496426168520433651055447705611183173848148374385390947883953844171039037312511120754367123972737201 : Int) = (738845967167166853154359131678737798728845588284315766048939119122239686373021425952706839613592251637190204324861819937925371562870961 : Int) * 11168080606803468248045657352119236049874508005074563166504882411952824678219855815902564560448596124822753028382820850249 * 1620301029612762417675049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P06LogP5 * (q11EdgeS005G035082P06LogY ^ 2)) = N3.frac (738845967167166853154359131678737798728845588284315766048939119122239686373021425952706839613592251637190204324861819937925371562870961) (18095652506001984076491927339817500465118936745496426168520433651055447705611183173848148374385390947883953844171039037312511120754367123972737201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18095652506001984076491927339817500465118936745496426168520433651055447705611183173848148374385390947883953844171039037312511120754367123972737201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18095652506001984076491927339817500465118936745496426168520433651055447705611183173848148374385390947883953844171039037312511120754367123972737201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (738845967167166853154359131678737798728845588284315766048939119122239686373021425952706839613592251637190204324861819937925371562870961 : Int) * 18095652506001984076491927339817500465118936745496426168520433651055447705611183173848148374385390947883953844171039037312511120754367123972737201 = (738845967167166853154359131678737798728845588284315766048939119122239686373021425952706839613592251637190204324861819937925371562870961 : Int) * 18095652506001984076491927339817500465118936745496426168520433651055447705611183173848148374385390947883953844171039037312511120754367123972737201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P06LogP5 * (q11EdgeS005G035082P06LogY ^ 2)) = q11EdgeS005G035082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P06LogY ^ 2) 5 q11EdgeS005G035082P06LogP5 q11EdgeS005G035082P06LogP6 q11EdgeS005G035082P06LogP5_exact hBridge19
def q11EdgeS005G035082P06LogPositive : QI := ⟨((301429885947 : Rat) / 1099511627776), ((301429885973 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G035082P06LogPositive_exact : logPos q11EdgeS005G035082P06LogArgument q11EdgeS005G035082P06LogK = q11EdgeS005G035082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082P06LogArgument q11EdgeS005G035082P06LogK q11EdgeS005G035082P06LogDown q11EdgeS005G035082P06LogUp q11EdgeS005G035082P06LogY q11EdgeS005G035082P06LogH0 q11EdgeS005G035082P06LogP6 q11EdgeS005G035082P06LogPositive
    q11EdgeS005G035082P06LogDown_exact q11EdgeS005G035082P06LogUp_exact q11EdgeS005G035082P06LogY_exact q11EdgeS005G035082P06LogH0_exact q11EdgeS005G035082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P06LogDown = N3.frac (723154642355) (549755813888) := by simp only [q11EdgeS005G035082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P06LogUp = N3.frac (1446309284711) (1099511627776) := by simp only [q11EdgeS005G035082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P06LogY = N3.frac (173398828467) (1272910456243) := by simp only [q11EdgeS005G035082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082P06LogH0 = N3.frac (4326607028374385269740013146943485672491441514694222509709458777707353492552890457020472753878899807230237437067218389079148) (4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865) := by simp only [q11EdgeS005G035082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P06LogP6 = N3.frac (738845967167166853154359131678737798728845588284315766048939119122239686373021425952706839613592251637190204324861819937925371562870961) (18095652506001984076491927339817500465118936745496426168520433651055447705611183173848148374385390947883953844171039037312511120754367123972737201) := by simp only [q11EdgeS005G035082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (723154642355 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1272910456243 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1272910456243 ≤ (173398828467 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G035082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (173398828467 : Int) * (4326607028374385269740013146943485672491441514694222509709458777707353492552890457020472753878899807230237437067218389079148 : Int) * (5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195 : Int) = (750228589957206633244220065353178337467415607732026148917040684603084871779712014281934190957094456564595307725700308996763250138506116 : Int) * 1272910456243 * 4299711033619335275497578080565905879201685581953706819104379728601837501114644489122487355772709508056759915927386027345865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogH0) = N3.frac (750228589957206633244220065353178337467415607732026148917040684603084871779712014281934190957094456564595307725700308996763250138506116) (5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (750228589957206633244220065353178337467415607732026148917040684603084871779712014281934190957094456564595307725700308996763250138506116 : Int) * (5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195 : Int) = (1500457179914413266488440130706356674934831215464052297834081369206169743559424028563868381914188913129190615451400617993526500277012232 : Int) * 1 * 5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogH0)) = N3.frac (1500457179914413266488440130706356674934831215464052297834081369206169743559424028563868381914188913129190615451400617993526500277012232) (5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (18095652506001984076491927339817500465118936745496426168520433651055447705611183173848148374385390947883953844171039037312511120754367123972737201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (23034145287429771846670560241033499817410410479968913409697309603033200197440158724986091333239666766184885923202511027112832031291452722110856653218448795843 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (173398828467 : Int) * (738845967167166853154359131678737798728845588284315766048939119122239686373021425952706839613592251637190204324861819937925371562870961 : Int) * (23034145287429771846670560241033499817410410479968913409697309603033200197440158724986091333239666766184885923202511027112832031291452722110856653218448795843 : Int) = (128115025124354279084480896947276521312852266807841774343583696644003318982255419615289155336494963403317444157579396258893762091477501472494446787 : Int) * 1272910456243 * 18095652506001984076491927339817500465118936745496426168520433651055447705611183173848148374385390947883953844171039037312511120754367123972737201 := by decide +kernel
  have hBridge31 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogP6) = N3.frac (128115025124354279084480896947276521312852266807841774343583696644003318982255419615289155336494963403317444157579396258893762091477501472494446787) (23034145287429771846670560241033499817410410479968913409697309603033200197440158724986091333239666766184885923202511027112832031291452722110856653218448795843) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1272910456243 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (173398828467 : Int) * (173398828467 : Int) * (1620301029612762417675049 : Int) = (30067153713728089570089 : Int) * 1272910456243 * 1272910456243 := by decide +kernel
  have hBridge36 : (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) = N3.frac (30067153713728089570089) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G035082P06LogY ^ 2) = (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogY) := pow_two q11EdgeS005G035082P06LogY
  have hBridge38 : (q11EdgeS005G035082P06LogY ^ 2) = N3.frac (30067153713728089570089) (1620301029612762417675049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1620301029612762417675049 - (30067153713728089570089 : Int) * 1) * (1620301029612762417675049 : Int) = (1590233875899034328104960 : Int) * 1 * 1620301029612762417675049 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G035082P06LogY ^ 2)) = N3.frac (1590233875899034328104960) (1620301029612762417675049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (23034145287429771846670560241033499817410410479968913409697309603033200197440158724986091333239666766184885923202511027112832031291452722110856653218448795843 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1620301029612762417675049 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (22606711635062708417788458548257395155123220199913939321054123774286003728133063423209933098625002009736426818065928397448052809783931840643570221271713054720 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1590233875899034328104960 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (128115025124354279084480896947276521312852266807841774343583696644003318982255419615289155336494963403317444157579396258893762091477501472494446787 : Int) * 1620301029612762417675049 * (22606711635062708417788458548257395155123220199913939321054123774286003728133063423209933098625002009736426818065928397448052809783931840643570221271713054720 : Int) = (128115025124354279084480896947276521312852266807841774343583696644003318982255419615289155336494963403317444157579396258893762091477501472494446787 : Int) * 23034145287429771846670560241033499817410410479968913409697309603033200197440158724986091333239666766184885923202511027112832031291452722110856653218448795843 * (1590233875899034328104960 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogP6) / ((1 : Rat) - (q11EdgeS005G035082P06LogY ^ 2))) = N3.frac (128115025124354279084480896947276521312852266807841774343583696644003318982255419615289155336494963403317444157579396258893762091477501472494446787) (22606711635062708417788458548257395155123220199913939321054123774286003728133063423209933098625002009736426818065928397448052809783931840643570221271713054720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (22606711635062708417788458548257395155123220199913939321054123774286003728133063423209933098625002009736426818065928397448052809783931840643570221271713054720 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11303355817531354208894229274128697577561610099956969660527061887143001864066531711604966549312501004868213409032964198724026404891965920321785110635856527360 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (128115025124354279084480896947276521312852266807841774343583696644003318982255419615289155336494963403317444157579396258893762091477501472494446787 : Int) * (11303355817531354208894229274128697577561610099956969660527061887143001864066531711604966549312501004868213409032964198724026404891965920321785110635856527360 : Int) = (128115025124354279084480896947276521312852266807841774343583696644003318982255419615289155336494963403317444157579396258893762091477501472494446787 : Int) * 1 * 22606711635062708417788458548257395155123220199913939321054123774286003728133063423209933098625002009736426818065928397448052809783931840643570221271713054720 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogP6) / ((1 : Rat) - (q11EdgeS005G035082P06LogY ^ 2)))) = N3.frac (128115025124354279084480896947276521312852266807841774343583696644003318982255419615289155336494963403317444157579396258893762091477501472494446787) (11303355817531354208894229274128697577561610099956969660527061887143001864066531711604966549312501004868213409032964198724026404891965920321785110635856527360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G035082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G035082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G035082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G035082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1446309284711 : Int) * 549755813888 - (723154642355 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G035082P06LogUp - q11EdgeS005G035082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1446309284710 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (723154642355 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1446309284710 : Int) = (1 : Int) * 1099511627776 * (723154642355 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G035082P06LogUp - q11EdgeS005G035082P06LogDown) / q11EdgeS005G035082P06LogDown) = N3.frac (1) (1446309284710) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (11303355817531354208894229274128697577561610099956969660527061887143001864066531711604966549312501004868213409032964198724026404891965920321785110635856527360 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1500457179914413266488440130706356674934831215464052297834081369206169743559424028563868381914188913129190615451400617993526500277012232 : Int) * 11303355817531354208894229274128697577561610099956969660527061887143001864066531711604966549312501004868213409032964198724026404891965920321785110635856527360 - (128115025124354279084480896947276521312852266807841774343583696644003318982255419615289155336494963403317444157579396258893762091477501472494446787 : Int) * 5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195) * (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) = (238607783673718352036818461101916228079277730952475318553461450668869966723463049946165311472857526505110385474822677739620045458572735269665737117915457584473 : Int) * 5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195 * 11303355817531354208894229274128697577561610099956969660527061887143001864066531711604966549312501004868213409032964198724026404891965920321785110635856527360 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogP6) / ((1 : Rat) - (q11EdgeS005G035082P06LogY ^ 2))))) = N3.frac (238607783673718352036818461101916228079277730952475318553461450668869966723463049946165311472857526505110385474822677739620045458572735269665737117915457584473) (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G035082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((238607783673718352036818461101916228079277730952475318553461450668869966723463049946165311472857526505110385474822677739620045458572735269665737117915457584473 : Int) * 1 + (0 : Int) * 870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720) * (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) = (238607783673718352036818461101916228079277730952475318553461450668869966723463049946165311472857526505110385474822677739620045458572735269665737117915457584473 : Int) * 870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogP6) / ((1 : Rat) - (q11EdgeS005G035082P06LogY ^ 2))))) + ((q11EdgeS005G035082P06LogK : Rat) * L2.lo)) = N3.frac (238607783673718352036818461101916228079277730952475318553461450668869966723463049946165311472857526505110385474822677739620045458572735269665737117915457584473) (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (11303355817531354208894229274128697577561610099956969660527061887143001864066531711604966549312501004868213409032964198724026404891965920321785110635856527360 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1500457179914413266488440130706356674934831215464052297834081369206169743559424028563868381914188913129190615451400617993526500277012232 : Int) * 11303355817531354208894229274128697577561610099956969660527061887143001864066531711604966549312501004868213409032964198724026404891965920321785110635856527360 + (128115025124354279084480896947276521312852266807841774343583696644003318982255419615289155336494963403317444157579396258893762091477501472494446787 : Int) * 5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195) * (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) = (238607783693448065905969020080926286209158315234654567641869083917781856006639561069432646093612056426930609838933564139887272482442374631753272344679602389671 : Int) * 5473147133517449177120006213374663464325213638739327914411216268974085490031989137697651030747638319708834348923443270527208291509485195 * 11303355817531354208894229274128697577561610099956969660527061887143001864066531711604966549312501004868213409032964198724026404891965920321785110635856527360 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogP6) / ((1 : Rat) - (q11EdgeS005G035082P06LogY ^ 2))))) = N3.frac (238607783693448065905969020080926286209158315234654567641869083917781856006639561069432646093612056426930609838933564139887272482442374631753272344679602389671) (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1446309284710 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((238607783693448065905969020080926286209158315234654567641869083917781856006639561069432646093612056426930609838933564139887272482442374631753272344679602389671 : Int) * 1446309284710 + (1 : Int) * 870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720) * (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) = (238607783694049844797352151976249743185894596255436208737206007362554107167492728087703251593522165915905503842450641535622508108800791023182732143369424667303 : Int) * 870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 * 1446309284710 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogP6) / ((1 : Rat) - (q11EdgeS005G035082P06LogY ^ 2))))) + ((q11EdgeS005G035082P06LogUp - q11EdgeS005G035082P06LogDown) / q11EdgeS005G035082P06LogDown)) = N3.frac (238607783694049844797352151976249743185894596255436208737206007362554107167492728087703251593522165915905503842450641535622508108800791023182732143369424667303) (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G035082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((238607783694049844797352151976249743185894596255436208737206007362554107167492728087703251593522165915905503842450641535622508108800791023182732143369424667303 : Int) * 1 + (0 : Int) * 870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720) * (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Int) = (238607783694049844797352151976249743185894596255436208737206007362554107167492728087703251593522165915905503842450641535622508108800791023182732143369424667303 : Int) * 870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogP6) / ((1 : Rat) - (q11EdgeS005G035082P06LogY ^ 2))))) + ((q11EdgeS005G035082P06LogUp - q11EdgeS005G035082P06LogDown) / q11EdgeS005G035082P06LogDown)) + ((q11EdgeS005G035082P06LogK : Rat) * L2.hi)) = N3.frac (238607783694049844797352151976249743185894596255436208737206007362554107167492728087703251593522165915905503842450641535622508108800791023182732143369424667303) (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Nat) := by decide +kernel
  have hInt113 : (301429885947 : Int) * 870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 ≤ (238607783673718352036818461101916228079277730952475318553461450668869966723463049946165311472857526505110385474822677739620045458572735269665737117915457584473 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (238607783673718352036818461101916228079277730952475318553461450668869966723463049946165311472857526505110385474822677739620045458572735269665737117915457584473 : Int) * 1099511627776 < ((301429885947 : Int)+1) * 870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogP6) / ((1 : Rat) - (q11EdgeS005G035082P06LogY ^ 2))))) + ((q11EdgeS005G035082P06LogK : Rat) * L2.lo))) = N3.frac (301429885947) 1099511627776 := root129_rdn_cert (301429885947 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 : Nat) := by decide +kernel
  have hInt117 : ((301429885973 : Int)-1) * 870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 < (238607783694049844797352151976249743185894596255436208737206007362554107167492728087703251593522165915905503842450641535622508108800791023182732143369424667303 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (238607783694049844797352151976249743185894596255436208737206007362554107167492728087703251593522165915905503842450641535622508108800791023182732143369424667303 : Int) * 1099511627776 ≤ (301429885973 : Int) * 870358397949914274084855654107909713472243977696686663860583765310011143533122941793582424297062577374852432495538243301750033176681375864777453518960952606720 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogP6) / ((1 : Rat) - (q11EdgeS005G035082P06LogY ^ 2))))) + ((q11EdgeS005G035082P06LogUp - q11EdgeS005G035082P06LogDown) / q11EdgeS005G035082P06LogDown)) + ((q11EdgeS005G035082P06LogK : Rat) * L2.hi))) = N3.frac (301429885973) 1099511627776 := root129_rup_cert (301429885973 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G035082P06LogPositive.lo = N3.frac (301429885947) (1099511627776) := by simp only [q11EdgeS005G035082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G035082P06LogPositive.hi = N3.frac (301429885973) (1099511627776) := by simp only [q11EdgeS005G035082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (301429885947 : Int) * 1099511627776 = (301429885947 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogP6) / ((1 : Rat) - (q11EdgeS005G035082P06LogY ^ 2))))) + ((q11EdgeS005G035082P06LogK : Rat) * L2.lo))) = q11EdgeS005G035082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (301429885973 : Int) * 1099511627776 = (301429885973 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P06LogY * q11EdgeS005G035082P06LogP6) / ((1 : Rat) - (q11EdgeS005G035082P06LogY ^ 2))))) + ((q11EdgeS005G035082P06LogUp - q11EdgeS005G035082P06LogDown) / q11EdgeS005G035082P06LogDown)) + ((q11EdgeS005G035082P06LogK : Rat) * L2.hi))) = q11EdgeS005G035082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G035082P06LogValue : QI := ⟨((301429885947 : Rat) / 1099511627776), ((301429885973 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G035082P06LogValue_exact : logI q11EdgeS005G035082P06LogArgument = q11EdgeS005G035082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082P06LogArgument q11EdgeS005G035082P06LogK q11EdgeS005G035082P06LogPositive q11EdgeS005G035082P06LogValue q11EdgeS005G035082P06LogK_exact q11EdgeS005G035082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P06LogArgument = N3.frac (87033204724046465499816881765677433001361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 66164285611861082016257581382184025000000 < (87033204724046465499816881765677433001361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P06LogPositive.lo = N3.frac (301429885947) (1099511627776) := by simp only [q11EdgeS005G035082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082P06LogPositive.hi = N3.frac (301429885973) (1099511627776) := by simp only [q11EdgeS005G035082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082P06LogValue.lo = N3.frac (301429885947) (1099511627776) := by simp only [q11EdgeS005G035082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082P06LogValue.hi = N3.frac (301429885973) (1099511627776) := by simp only [q11EdgeS005G035082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (301429885947 : Int) * 1099511627776 = (301429885947 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P06LogPositive.lo = q11EdgeS005G035082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (301429885973 : Int) * 1099511627776 = (301429885973 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082P06LogPositive.hi = q11EdgeS005G035082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082P06AtanMagnitude : Rat := ((287869892118066054231 : Rat) / 64530070013750000000)
def q11EdgeS005G035082P06AtanReduced : Rat := ((64530070013750000000 : Rat) / 287869892118066054231)
def q11EdgeS005G035082P06AtanRatio : Rat := ((-29749612063066054231 : Rat) / 1216009638486014216924)
def q11EdgeS005G035082P06AtanDown : Rat := ((-13449747169 : Rat) / 549755813888)
def q11EdgeS005G035082P06AtanUp : Rat := ((-26899494337 : Rat) / 1099511627776)
def q11EdgeS005G035082P06AtanIndex : Nat := 1
theorem q11EdgeS005G035082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082P06AtanArgument = q11EdgeS005G035082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082P06AtanArgument = N3.frac (-287869892118066054231) (64530070013750000000) := by simp only [q11EdgeS005G035082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-287869892118066054231 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G035082P06AtanArgument) = N3.frac (287869892118066054231) (64530070013750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-287869892118066054231) (64530070013750000000))
  have hBridge8 : q11EdgeS005G035082P06AtanMagnitude = N3.frac (287869892118066054231) (64530070013750000000) := by simp only [q11EdgeS005G035082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (287869892118066054231 : Int) * 64530070013750000000 = (287869892118066054231 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G035082P06AtanArgument) = q11EdgeS005G035082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G035082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082P06AtanMagnitude = q11EdgeS005G035082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G035082P06AtanMagnitude = N3.frac (287869892118066054231) (64530070013750000000) := by simp only [q11EdgeS005G035082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 64530070013750000000 < (287869892118066054231 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (287869892118066054231 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (287869892118066054231 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 64530070013750000000 * (287869892118066054231 : Int) = (64530070013750000000 : Int) * 1 * (287869892118066054231 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082P06AtanMagnitude) = N3.frac (64530070013750000000) (287869892118066054231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082P06AtanReduced = N3.frac (64530070013750000000) (287869892118066054231) := by simp only [q11EdgeS005G035082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (287869892118066054231 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (287869892118066054231 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (64530070013750000000 : Int) * 287869892118066054231 = (64530070013750000000 : Int) * 287869892118066054231 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082P06AtanMagnitude) = q11EdgeS005G035082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082P06AtanIndex_exact : atIdx q11EdgeS005G035082P06AtanReduced = q11EdgeS005G035082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G035082P06AtanReduced = N3.frac (64530070013750000000) (287869892118066054231) := by simp only [q11EdgeS005G035082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (287869892118066054231 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 287869892118066054231 ≤ (64530070013750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (287869892118066054231 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (64530070013750000000 : Int) * 8 < (3 : Int) * 287869892118066054231 := by decide +kernel
  have hBridge25 : q11EdgeS005G035082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G035082P06AtanIndex]
theorem q11EdgeS005G035082P06AtanRatio_exact : (q11EdgeS005G035082P06AtanReduced - (q11EdgeS005G035082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082P06AtanReduced * ((q11EdgeS005G035082P06AtanIndex : Rat) / 4)) = q11EdgeS005G035082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G035082P06AtanReduced = N3.frac (64530070013750000000) (287869892118066054231) := by simp only [q11EdgeS005G035082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G035082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G035082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G035082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (287869892118066054231 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1151479568472264216924 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((64530070013750000000 : Int) * 4 - (1 : Int) * 287869892118066054231) * (1151479568472264216924 : Int) = (-29749612063066054231 : Int) * 287869892118066054231 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P06AtanReduced - ((q11EdgeS005G035082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-29749612063066054231) (1151479568472264216924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (287869892118066054231 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (287869892118066054231 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64530070013750000000 : Int) * (1 : Int) * (287869892118066054231 : Int) = (16132517503437500000 : Int) * 287869892118066054231 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P06AtanReduced * ((q11EdgeS005G035082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (16132517503437500000) (287869892118066054231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (287869892118066054231 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (287869892118066054231 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 287869892118066054231 + (16132517503437500000 : Int) * 1) * (287869892118066054231 : Int) = (304002409621503554231 : Int) * 1 * 287869892118066054231 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082P06AtanReduced * ((q11EdgeS005G035082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (304002409621503554231) (287869892118066054231) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1151479568472264216924 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (287869892118066054231 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1216009638486014216924 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (304002409621503554231 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-29749612063066054231 : Int) * 287869892118066054231 * (1216009638486014216924 : Int) = (-29749612063066054231 : Int) * 1151479568472264216924 * (304002409621503554231 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082P06AtanReduced - ((q11EdgeS005G035082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P06AtanReduced * ((q11EdgeS005G035082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-29749612063066054231) (1216009638486014216924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082P06AtanRatio = N3.frac (-29749612063066054231) (1216009638486014216924) := by simp only [q11EdgeS005G035082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1216009638486014216924 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1216009638486014216924 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-29749612063066054231 : Int) * 1216009638486014216924 = (-29749612063066054231 : Int) * 1216009638486014216924 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082P06AtanReduced - ((q11EdgeS005G035082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P06AtanReduced * ((q11EdgeS005G035082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082P06AtanDown_exact : rdn q11EdgeS005G035082P06AtanRatio = q11EdgeS005G035082P06AtanDown := by
  have hBridge1 : q11EdgeS005G035082P06AtanRatio = N3.frac (-29749612063066054231) (1216009638486014216924) := by simp only [q11EdgeS005G035082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1216009638486014216924 : Nat) := by decide +kernel
  have hInt3 : (-26899494338 : Int) * 1216009638486014216924 ≤ (-29749612063066054231 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-29749612063066054231 : Int) * 1099511627776 < ((-26899494338 : Int)+1) * 1216009638486014216924 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082P06AtanRatio) = N3.frac (-26899494338) 1099511627776 := root129_rdn_cert (-26899494338 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-26899494338 : Int) * 549755813888 = (-13449747169 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082P06AtanRatio) = q11EdgeS005G035082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082P06AtanUp_exact : rup q11EdgeS005G035082P06AtanRatio = q11EdgeS005G035082P06AtanUp := by
  have hBridge1 : q11EdgeS005G035082P06AtanRatio = N3.frac (-29749612063066054231) (1216009638486014216924) := by simp only [q11EdgeS005G035082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1216009638486014216924 : Nat) := by decide +kernel
  have hInt3 : ((-26899494337 : Int)-1) * 1216009638486014216924 < (-29749612063066054231 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-29749612063066054231 : Int) * 1099511627776 ≤ (-26899494337 : Int) * 1216009638486014216924 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082P06AtanRatio) = N3.frac (-26899494337) 1099511627776 := root129_rup_cert (-26899494337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P06AtanUp = N3.frac (-26899494337) (1099511627776) := by simp only [q11EdgeS005G035082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-26899494337 : Int) * 1099511627776 = (-26899494337 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082P06AtanRatio) = q11EdgeS005G035082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082P06AtanH0 : Rat := ((8736046232971707892587233497545487606597626655854528570160468644810172849864768184118672820030676182923640514254774178437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G035082P06AtanH1 : Rat := ((9633513407074466743205885170707927644524221910429623561981295652680341198919205866585973289475643 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G035082P06AtanH2 : Rat := ((19123465442633076697536420639425849421573935853949635585494466500343955717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G035082P06AtanH3 : Rat := ((9038833670039367451419407363922098394774932937919 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G035082P06AtanH4 : Rat := ((3322917942650040018810935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G035082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P06AtanP1 : Rat := ((180895698910023514561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G035082P06AtanP2 : Rat := ((32723253884145882553993314209954579022721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G035082P06AtanP3 : Rat := ((5919495881982711065952973620765182763250522208689769093340481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G035082P06AtanP4 : Rat := ((1070811344766268589159160399581416751173425152120175258469101427395996979434243841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G035082P06AtanP5 : Rat := ((193705166612276306687411968164557421667423047110014061019776463488923457383136126247186635582288068801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G035082P06AtanP6 : Rat := ((35040431496810274376209214414788740540013605229137650569053924994145613122673083768617788519681418193931845190223393311361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G035082P06AtanH6_exact : hsum (-q11EdgeS005G035082P06AtanDown ^ 2) 6 0 = q11EdgeS005G035082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge8 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (-180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082P06AtanH5_exact : hsum (-q11EdgeS005G035082P06AtanDown ^ 2) 5 1 = q11EdgeS005G035082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge8 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (-180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-180895698910023514561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH6)) = q11EdgeS005G035082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P06AtanDown ^ 2) 5 0 q11EdgeS005G035082P06AtanH6 q11EdgeS005G035082P06AtanH5 q11EdgeS005G035082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a78d057b13e562d2 : q11EdgeS005G035082P06AtanH4 = N3.frac (3322917942650040018810935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanH4_exact : hsum (-q11EdgeS005G035082P06AtanDown ^ 2) 4 2 = q11EdgeS005G035082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge8 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (-180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P06AtanH4 = N3.frac (3322917942650040018810935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a78d057b13e562d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-180895698910023514561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-180895698910023514561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH5) = N3.frac (-180895698910023514561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-180895698910023514561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322917942650040018810935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH5)) = N3.frac (3322917942650040018810935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322917942650040018810935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322917942650040018810935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH5)) = q11EdgeS005G035082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P06AtanDown ^ 2) 4 1 q11EdgeS005G035082P06AtanH5 q11EdgeS005G035082P06AtanH4 q11EdgeS005G035082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f1a964303b32d0fd : q11EdgeS005G035082P06AtanH3 = N3.frac (9038833670039367451419407363922098394774932937919) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanH3_exact : hsum (-q11EdgeS005G035082P06AtanDown ^ 2) 3 3 = q11EdgeS005G035082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge8 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (-180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P06AtanH3 = N3.frac (9038833670039367451419407363922098394774932937919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f1a964303b32d0fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P06AtanH4 = N3.frac (3322917942650040018810935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a78d057b13e562d2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-180895698910023514561 : Int) * (3322917942650040018810935 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-601101563656336423698934072843255620878524535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH4) = N3.frac (-601101563656336423698934072843255620878524535) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-601101563656336423698934072843255620878524535 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038833670039367451419407363922098394774932937919 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH4)) = N3.frac (9038833670039367451419407363922098394774932937919) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038833670039367451419407363922098394774932937919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038833670039367451419407363922098394774932937919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH4)) = q11EdgeS005G035082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P06AtanDown ^ 2) 3 2 q11EdgeS005G035082P06AtanH4 q11EdgeS005G035082P06AtanH3 q11EdgeS005G035082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5967046119a1538a : q11EdgeS005G035082P06AtanH2 = N3.frac (19123465442633076697536420639425849421573935853949635585494466500343955717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanH2_exact : hsum (-q11EdgeS005G035082P06AtanDown ^ 2) 2 4 = q11EdgeS005G035082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge8 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (-180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P06AtanH2 = N3.frac (19123465442633076697536420639425849421573935853949635585494466500343955717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5967046119a1538a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P06AtanH3 = N3.frac (9038833670039367451419407363922098394774932937919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f1a964303b32d0fd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-180895698910023514561 : Int) * (9038833670039367451419407363922098394774932937919 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1635086134073224246544522161213026524107643381335189083210129605538559 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH3) = N3.frac (-1635086134073224246544522161213026524107643381335189083210129605538559) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1635086134073224246544522161213026524107643381335189083210129605538559 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19123465442633076697536420639425849421573935853949635585494466500343955717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH3)) = N3.frac (19123465442633076697536420639425849421573935853949635585494466500343955717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19123465442633076697536420639425849421573935853949635585494466500343955717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19123465442633076697536420639425849421573935853949635585494466500343955717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH3)) = q11EdgeS005G035082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P06AtanDown ^ 2) 2 3 q11EdgeS005G035082P06AtanH3 q11EdgeS005G035082P06AtanH2 q11EdgeS005G035082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_091d32aab86bc74b : q11EdgeS005G035082P06AtanH1 = N3.frac (9633513407074466743205885170707927644524221910429623561981295652680341198919205866585973289475643) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanH1_exact : hsum (-q11EdgeS005G035082P06AtanDown ^ 2) 1 5 = q11EdgeS005G035082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge8 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (-180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P06AtanH1 = N3.frac (9633513407074466743205885170707927644524221910429623561981295652680341198919205866585973289475643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_091d32aab86bc74b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P06AtanH2 = N3.frac (19123465442633076697536420639425849421573935853949635585494466500343955717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5967046119a1538a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-180895698910023514561 : Int) * (19123465442633076697536420639425849421573935853949635585494466500343955717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3459352646826792599779167674231310030948883796680927428208476361314204505168489962937688695237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH2) = N3.frac (-3459352646826792599779167674231310030948883796680927428208476361314204505168489962937688695237) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3459352646826792599779167674231310030948883796680927428208476361314204505168489962937688695237 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633513407074466743205885170707927644524221910429623561981295652680341198919205866585973289475643 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH2)) = N3.frac (9633513407074466743205885170707927644524221910429623561981295652680341198919205866585973289475643) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633513407074466743205885170707927644524221910429623561981295652680341198919205866585973289475643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633513407074466743205885170707927644524221910429623561981295652680341198919205866585973289475643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH2)) = q11EdgeS005G035082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P06AtanDown ^ 2) 1 4 q11EdgeS005G035082P06AtanH2 q11EdgeS005G035082P06AtanH1 q11EdgeS005G035082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d198f535dbcbcb2b : q11EdgeS005G035082P06AtanH0 = N3.frac (8736046232971707892587233497545487606597626655854528570160468644810172849864768184118672820030676182923640514254774178437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanH0_exact : hsum (-q11EdgeS005G035082P06AtanDown ^ 2) 0 6 = q11EdgeS005G035082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge8 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (-180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P06AtanH0 = N3.frac (8736046232971707892587233497545487606597626655854528570160468644810172849864768184118672820030676182923640514254774178437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d198f535dbcbcb2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P06AtanH1 = N3.frac (9633513407074466743205885170707927644524221910429623561981295652680341198919205866585973289475643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_091d32aab86bc74b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-180895698910023514561 : Int) * (9633513407074466743205885170707927644524221910429623561981295652680341198919205866585973289475643 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1742661140731817527766435062360190816856324763888882923744900515358410182453241068554864652602709581637308875665337723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH1) = N3.frac (-1742661140731817527766435062360190816856324763888882923744900515358410182453241068554864652602709581637308875665337723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1742661140731817527766435062360190816856324763888882923744900515358410182453241068554864652602709581637308875665337723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736046232971707892587233497545487606597626655854528570160468644810172849864768184118672820030676182923640514254774178437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH1)) = N3.frac (8736046232971707892587233497545487606597626655854528570160468644810172849864768184118672820030676182923640514254774178437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736046232971707892587233497545487606597626655854528570160468644810172849864768184118672820030676182923640514254774178437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736046232971707892587233497545487606597626655854528570160468644810172849864768184118672820030676182923640514254774178437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P06AtanDown ^ 2)) * q11EdgeS005G035082P06AtanH1)) = q11EdgeS005G035082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P06AtanDown ^ 2) 0 5 q11EdgeS005G035082P06AtanH1 q11EdgeS005G035082P06AtanH0 q11EdgeS005G035082P06AtanH1_exact hBridge33
theorem q11EdgeS005G035082P06AtanP0_exact : (q11EdgeS005G035082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G035082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bdd4a1370b6d885f : q11EdgeS005G035082P06AtanP1 = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanP1_exact : (q11EdgeS005G035082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G035082P06AtanP1 = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bdd4a1370b6d885f
  have hBridge2 : q11EdgeS005G035082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge10 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (180895698910023514561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P06AtanP0 * (q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180895698910023514561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (180895698910023514561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P06AtanP0 * (q11EdgeS005G035082P06AtanDown ^ 2)) = q11EdgeS005G035082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P06AtanDown ^ 2) 0 q11EdgeS005G035082P06AtanP0 q11EdgeS005G035082P06AtanP1 q11EdgeS005G035082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a509570d5436226a : q11EdgeS005G035082P06AtanP2 = N3.frac (32723253884145882553993314209954579022721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanP2_exact : (q11EdgeS005G035082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G035082P06AtanP2 = N3.frac (32723253884145882553993314209954579022721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a509570d5436226a
  have hBridge2 : q11EdgeS005G035082P06AtanP1 = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bdd4a1370b6d885f
  have hBridge3 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge10 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180895698910023514561 : Int) * (180895698910023514561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (32723253884145882553993314209954579022721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P06AtanP1 * (q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (32723253884145882553993314209954579022721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32723253884145882553993314209954579022721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (32723253884145882553993314209954579022721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P06AtanP1 * (q11EdgeS005G035082P06AtanDown ^ 2)) = q11EdgeS005G035082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P06AtanDown ^ 2) 1 q11EdgeS005G035082P06AtanP1 q11EdgeS005G035082P06AtanP2 q11EdgeS005G035082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f62c7ccc5da075d9 : q11EdgeS005G035082P06AtanP3 = N3.frac (5919495881982711065952973620765182763250522208689769093340481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanP3_exact : (q11EdgeS005G035082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G035082P06AtanP3 = N3.frac (5919495881982711065952973620765182763250522208689769093340481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f62c7ccc5da075d9
  have hBridge2 : q11EdgeS005G035082P06AtanP2 = N3.frac (32723253884145882553993314209954579022721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a509570d5436226a
  have hBridge3 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge10 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32723253884145882553993314209954579022721 : Int) * (180895698910023514561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5919495881982711065952973620765182763250522208689769093340481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P06AtanP2 * (q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (5919495881982711065952973620765182763250522208689769093340481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5919495881982711065952973620765182763250522208689769093340481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5919495881982711065952973620765182763250522208689769093340481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P06AtanP2 * (q11EdgeS005G035082P06AtanDown ^ 2)) = q11EdgeS005G035082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P06AtanDown ^ 2) 2 q11EdgeS005G035082P06AtanP2 q11EdgeS005G035082P06AtanP3 q11EdgeS005G035082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_74ee32755d800b86 : q11EdgeS005G035082P06AtanP4 = N3.frac (1070811344766268589159160399581416751173425152120175258469101427395996979434243841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanP4_exact : (q11EdgeS005G035082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G035082P06AtanP4 = N3.frac (1070811344766268589159160399581416751173425152120175258469101427395996979434243841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_74ee32755d800b86
  have hBridge2 : q11EdgeS005G035082P06AtanP3 = N3.frac (5919495881982711065952973620765182763250522208689769093340481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f62c7ccc5da075d9
  have hBridge3 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge10 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5919495881982711065952973620765182763250522208689769093340481 : Int) * (180895698910023514561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1070811344766268589159160399581416751173425152120175258469101427395996979434243841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P06AtanP3 * (q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (1070811344766268589159160399581416751173425152120175258469101427395996979434243841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1070811344766268589159160399581416751173425152120175258469101427395996979434243841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1070811344766268589159160399581416751173425152120175258469101427395996979434243841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P06AtanP3 * (q11EdgeS005G035082P06AtanDown ^ 2)) = q11EdgeS005G035082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P06AtanDown ^ 2) 3 q11EdgeS005G035082P06AtanP3 q11EdgeS005G035082P06AtanP4 q11EdgeS005G035082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_826d5f671b377898 : q11EdgeS005G035082P06AtanP5 = N3.frac (193705166612276306687411968164557421667423047110014061019776463488923457383136126247186635582288068801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanP5_exact : (q11EdgeS005G035082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G035082P06AtanP5 = N3.frac (193705166612276306687411968164557421667423047110014061019776463488923457383136126247186635582288068801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_826d5f671b377898
  have hBridge2 : q11EdgeS005G035082P06AtanP4 = N3.frac (1070811344766268589159160399581416751173425152120175258469101427395996979434243841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_74ee32755d800b86
  have hBridge3 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge10 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1070811344766268589159160399581416751173425152120175258469101427395996979434243841 : Int) * (180895698910023514561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (193705166612276306687411968164557421667423047110014061019776463488923457383136126247186635582288068801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P06AtanP4 * (q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (193705166612276306687411968164557421667423047110014061019776463488923457383136126247186635582288068801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193705166612276306687411968164557421667423047110014061019776463488923457383136126247186635582288068801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (193705166612276306687411968164557421667423047110014061019776463488923457383136126247186635582288068801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P06AtanP4 * (q11EdgeS005G035082P06AtanDown ^ 2)) = q11EdgeS005G035082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P06AtanDown ^ 2) 4 q11EdgeS005G035082P06AtanP4 q11EdgeS005G035082P06AtanP5 q11EdgeS005G035082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2a5a5aa44c3f5458 : q11EdgeS005G035082P06AtanP6 = N3.frac (35040431496810274376209214414788740540013605229137650569053924994145613122673083768617788519681418193931845190223393311361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanP6_exact : (q11EdgeS005G035082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G035082P06AtanP6 = N3.frac (35040431496810274376209214414788740540013605229137650569053924994145613122673083768617788519681418193931845190223393311361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a5a5aa44c3f5458
  have hBridge2 : q11EdgeS005G035082P06AtanP5 = N3.frac (193705166612276306687411968164557421667423047110014061019776463488923457383136126247186635582288068801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_826d5f671b377898
  have hBridge3 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13449747169 : Int) * (-13449747169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (180895698910023514561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P06AtanDown ^ 2) = (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanDown) := pow_two q11EdgeS005G035082P06AtanDown
  have hBridge10 : (q11EdgeS005G035082P06AtanDown ^ 2) = N3.frac (180895698910023514561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193705166612276306687411968164557421667423047110014061019776463488923457383136126247186635582288068801 : Int) * (180895698910023514561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (35040431496810274376209214414788740540013605229137650569053924994145613122673083768617788519681418193931845190223393311361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P06AtanP5 * (q11EdgeS005G035082P06AtanDown ^ 2)) = N3.frac (35040431496810274376209214414788740540013605229137650569053924994145613122673083768617788519681418193931845190223393311361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35040431496810274376209214414788740540013605229137650569053924994145613122673083768617788519681418193931845190223393311361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (35040431496810274376209214414788740540013605229137650569053924994145613122673083768617788519681418193931845190223393311361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P06AtanP5 * (q11EdgeS005G035082P06AtanDown ^ 2)) = q11EdgeS005G035082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P06AtanDown ^ 2) 5 q11EdgeS005G035082P06AtanP5 q11EdgeS005G035082P06AtanP6 q11EdgeS005G035082P06AtanP5_exact hBridge19
def q11EdgeS005G035082P06AtanSeries : QI := ⟨((-461649169175315906816277699958413391089378677527204794038275187523203576608848938065129603561634442081413247072573701327573535378450363822356126861823450601 : Rat) / (45045 * 2 ^ 507)), ((-461649169158150481587305656468243758315374528153809642810915592571407392267654982942523289289271271779316398046943133961985328219591017822878782150128296471 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G035082P06AtanShifted : QI := ⟨((396916996215122610226746630422260942958224260084594453011892561643250552565932050439164739415317251674677138786643685955365433218682517436186199796426113230831545564627047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((396916996216759632747452732102342897024586511998252265836440219327441560830704114571820287803634321970509236389553592120665497303175199655645881659247612336065912838193049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G035082P06AtanPositive : QI := ⟨((2430399041192968996399638164853882500549807142046172362811970709221461900373483098881378680421449583240266743346512459443083186224624128396979090506110657212699336152547431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2430399041194606018929343892994699422300174772981656298916034885519178900669644009429799020488175379447031269007822045342200492172308091341451601429058462929877501248700313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G035082P06AtanValue : QI := ⟨((-371161516757 : Rat) / 274877906944), ((-742323033513 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_265c9d70de5082b5 : q11EdgeS005G035082P06AtanSeries.lo = N3.frac (-461649169175315906816277699958413391089378677527204794038275187523203576608848938065129603561634442081413247072573701327573535378450363822356126861823450601) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2d162a6b1270088 : q11EdgeS005G035082P06AtanSeries.hi = N3.frac (-461649169158150481587305656468243758315374528153809642810915592571407392267654982942523289289271271779316398046943133961985328219591017822878782150128296471) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanSeries_exact : atser q11EdgeS005G035082P06AtanRatio = q11EdgeS005G035082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082P06AtanRatio q11EdgeS005G035082P06AtanDown q11EdgeS005G035082P06AtanUp q11EdgeS005G035082P06AtanH0 q11EdgeS005G035082P06AtanP6 q11EdgeS005G035082P06AtanSeries
    q11EdgeS005G035082P06AtanDown_exact q11EdgeS005G035082P06AtanUp_exact q11EdgeS005G035082P06AtanH0_exact q11EdgeS005G035082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P06AtanDown = N3.frac (-13449747169) (549755813888) := by simp only [q11EdgeS005G035082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P06AtanUp = N3.frac (-26899494337) (1099511627776) := by simp only [q11EdgeS005G035082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P06AtanH0 = N3.frac (8736046232971707892587233497545487606597626655854528570160468644810172849864768184118672820030676182923640514254774178437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d198f535dbcbcb2b
  have hBridge7 : q11EdgeS005G035082P06AtanP6 = N3.frac (35040431496810274376209214414788740540013605229137650569053924994145613122673083768617788519681418193931845190223393311361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a5a5aa44c3f5458
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-13449747169 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-13449747169 : Int) * (8736046232971707892587233497545487606597626655854528570160468644810172849864768184118672820030676182923640514254774178437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-117497613090164342685420099819154390385561014836698382912345381031248888829869327917191390521244833484432960149771853151167341594853 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanH0) = N3.frac (-117497613090164342685420099819154390385561014836698382912345381031248888829869327917191390521244833484432960149771853151167341594853) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G035082P06AtanDown) = N3.frac (13449747169) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13449747169) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13449747169 : Int) * (35040431496810274376209214414788740540013605229137650569053924994145613122673083768617788519681418193931845190223393311361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (471284944324762420321533122527018854811123518152077712052444266698348301670441558129466952185625855135739927826153350667051145287009 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G035082P06AtanDown) * q11EdgeS005G035082P06AtanP6) = N3.frac (471284944324762420321533122527018854811123518152077712052444266698348301670441558129466952185625855135739927826153350667051145287009) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (471284944324762420321533122527018854811123518152077712052444266698348301670441558129466952185625855135739927826153350667051145287009 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (471284944324762420321533122527018854811123518152077712052444266698348301670441558129466952185625855135739927826153350667051145287009 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G035082P06AtanDown) * q11EdgeS005G035082P06AtanP6) / (13 : Rat)) = N3.frac (471284944324762420321533122527018854811123518152077712052444266698348301670441558129466952185625855135739927826153350667051145287009) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-117497613090164342685420099819154390385561014836698382912345381031248888829869327917191390521244833484432960149771853151167341594853 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (471284944324762420321533122527018854811123518152077712052444266698348301670441558129466952185625855135739927826153350667051145287009 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-461649169175315906816277699958413391089378677527204794038275187523203576608848938065129603561634442081413247072573701327573535378450363822356126861823450601 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanH0) - (((-q11EdgeS005G035082P06AtanDown) * q11EdgeS005G035082P06AtanP6) / (13 : Rat))) = N3.frac (-461649169175315906816277699958413391089378677527204794038275187523203576608848938065129603561634442081413247072573701327573535378450363822356126861823450601) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-117497613090164342685420099819154390385561014836698382912345381031248888829869327917191390521244833484432960149771853151167341594853 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (471284944324762420321533122527018854811123518152077712052444266698348301670441558129466952185625855135739927826153350667051145287009 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-461649169175315906813011695294242787516550452988092553374434101542409678064325499296910049831058282083576041093927314151482857678615121102233462424984478231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanH0) + (((-q11EdgeS005G035082P06AtanDown) * q11EdgeS005G035082P06AtanP6) / (13 : Rat))) = N3.frac (-461649169175315906813011695294242787516550452988092553374434101542409678064325499296910049831058282083576041093927314151482857678615121102233462424984478231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-26899494337 : Int) * 549755813888 - (-13449747169 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G035082P06AtanUp - q11EdgeS005G035082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-461649169175315906813011695294242787516550452988092553374434101542409678064325499296910049831058282083576041093927314151482857678615121102233462424984478231 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-461649169158150481587305656468243758315374528153809642810915592571407392267654982942523289289271271779316398046943133961985328219591017822878782150128296471 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanH0) + (((-q11EdgeS005G035082P06AtanDown) * q11EdgeS005G035082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P06AtanUp - q11EdgeS005G035082P06AtanDown)) = N3.frac (-461649169158150481587305656468243758315374528153809642810915592571407392267654982942523289289271271779316398046943133961985328219591017822878782150128296471) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G035082P06AtanSeries.lo = N3.frac (-461649169175315906816277699958413391089378677527204794038275187523203576608848938065129603561634442081413247072573701327573535378450363822356126861823450601) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_265c9d70de5082b5
  have hBridge53 : q11EdgeS005G035082P06AtanSeries.hi = N3.frac (-461649169158150481587305656468243758315374528153809642810915592571407392267654982942523289289271271779316398046943133961985328219591017822878782150128296471) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2d162a6b1270088
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-461649169175315906816277699958413391089378677527204794038275187523203576608848938065129603561634442081413247072573701327573535378450363822356126861823450601 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-461649169175315906816277699958413391089378677527204794038275187523203576608848938065129603561634442081413247072573701327573535378450363822356126861823450601 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanH0) - (((-q11EdgeS005G035082P06AtanDown) * q11EdgeS005G035082P06AtanP6) / (13 : Rat))) = q11EdgeS005G035082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-461649169158150481587305656468243758315374528153809642810915592571407392267654982942523289289271271779316398046943133961985328219591017822878782150128296471 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-461649169158150481587305656468243758315374528153809642810915592571407392267654982942523289289271271779316398046943133961985328219591017822878782150128296471 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G035082P06AtanDown * q11EdgeS005G035082P06AtanH0) + (((-q11EdgeS005G035082P06AtanDown) * q11EdgeS005G035082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P06AtanUp - q11EdgeS005G035082P06AtanDown)) = q11EdgeS005G035082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c42e198d553ae50d : q11EdgeS005G035082P06AtanShifted.lo = N3.frac (396916996215122610226746630422260942958224260084594453011892561643250552565932050439164739415317251674677138786643685955365433218682517436186199796426113230831545564627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30bbf06005e40a16 : q11EdgeS005G035082P06AtanShifted.hi = N3.frac (396916996216759632747452732102342897024586511998252265836440219327441560830704114571820287803634321970509236389553592120665497303175199655645881659247612336065912838193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanShifted_exact : atanS q11EdgeS005G035082P06AtanReduced = q11EdgeS005G035082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082P06AtanReduced q11EdgeS005G035082P06AtanRatio q11EdgeS005G035082P06AtanIndex q11EdgeS005G035082P06AtanSeries q11EdgeS005G035082P06AtanShifted
    q11EdgeS005G035082P06AtanIndex_exact q11EdgeS005G035082P06AtanRatio_exact q11EdgeS005G035082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P06AtanSeries.lo = N3.frac (-461649169175315906816277699958413391089378677527204794038275187523203576608848938065129603561634442081413247072573701327573535378450363822356126861823450601) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_265c9d70de5082b5
  have hBridge9 : q11EdgeS005G035082P06AtanSeries.hi = N3.frac (-461649169158150481587305656468243758315374528153809642810915592571407392267654982942523289289271271779316398046943133961985328219591017822878782150128296471) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2d162a6b1270088
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-461649169175315906816277699958413391089378677527204794038275187523203576608848938065129603561634442081413247072573701327573535378450363822356126861823450601 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (396916996215122610226746630422260942958224260084594453011892561643250552565932050439164739415317251674677138786643685955365433218682517436186199796426113230831545564627047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G035082P06AtanSeries.lo) = N3.frac (396916996215122610226746630422260942958224260084594453011892561643250552565932050439164739415317251674677138786643685955365433218682517436186199796426113230831545564627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-461649169158150481587305656468243758315374528153809642810915592571407392267654982942523289289271271779316398046943133961985328219591017822878782150128296471 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (396916996216759632747452732102342897024586511998252265836440219327441560830704114571820287803634321970509236389553592120665497303175199655645881659247612336065912838193049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G035082P06AtanSeries.hi) = N3.frac (396916996216759632747452732102342897024586511998252265836440219327441560830704114571820287803634321970509236389553592120665497303175199655645881659247612336065912838193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G035082P06AtanShifted.lo = N3.frac (396916996215122610226746630422260942958224260084594453011892561643250552565932050439164739415317251674677138786643685955365433218682517436186199796426113230831545564627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c42e198d553ae50d
  have hBridge21 : q11EdgeS005G035082P06AtanShifted.hi = N3.frac (396916996216759632747452732102342897024586511998252265836440219327441560830704114571820287803634321970509236389553592120665497303175199655645881659247612336065912838193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30bbf06005e40a16
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (396916996215122610226746630422260942958224260084594453011892561643250552565932050439164739415317251674677138786643685955365433218682517436186199796426113230831545564627047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (396916996215122610226746630422260942958224260084594453011892561643250552565932050439164739415317251674677138786643685955365433218682517436186199796426113230831545564627047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G035082P06AtanSeries.lo) = q11EdgeS005G035082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (396916996216759632747452732102342897024586511998252265836440219327441560830704114571820287803634321970509236389553592120665497303175199655645881659247612336065912838193049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (396916996216759632747452732102342897024586511998252265836440219327441560830704114571820287803634321970509236389553592120665497303175199655645881659247612336065912838193049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G035082P06AtanSeries.hi) = q11EdgeS005G035082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G035082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3978638976f1c039 : q11EdgeS005G035082P06AtanPositive.lo = N3.frac (2430399041192968996399638164853882500549807142046172362811970709221461900373483098881378680421449583240266743346512459443083186224624128396979090506110657212699336152547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a197d7491834a947 : q11EdgeS005G035082P06AtanPositive.hi = N3.frac (2430399041194606018929343892994699422300174772981656298916034885519178900669644009429799020488175379447031269007822045342200492172308091341451601429058462929877501248700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G035082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P06AtanPositive_exact : atanP q11EdgeS005G035082P06AtanMagnitude = q11EdgeS005G035082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082P06AtanMagnitude q11EdgeS005G035082P06AtanReduced q11EdgeS005G035082P06AtanShifted q11EdgeS005G035082P06AtanPositive
    q11EdgeS005G035082P06AtanReduced_exact q11EdgeS005G035082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P06AtanMagnitude = N3.frac (287869892118066054231) (64530070013750000000) := by simp only [q11EdgeS005G035082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 64530070013750000000 < (287869892118066054231 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082P06AtanShifted.lo = N3.frac (396916996215122610226746630422260942958224260084594453011892561643250552565932050439164739415317251674677138786643685955365433218682517436186199796426113230831545564627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c42e198d553ae50d
  have hBridge24 : q11EdgeS005G035082P06AtanShifted.hi = N3.frac (396916996216759632747452732102342897024586511998252265836440219327441560830704114571820287803634321970509236389553592120665497303175199655645881659247612336065912838193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30bbf06005e40a16
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (396916996216759632747452732102342897024586511998252265836440219327441560830704114571820287803634321970509236389553592120665497303175199655645881659247612336065912838193049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2430399041192968996399638164853882500549807142046172362811970709221461900373483098881378680421449583240266743346512459443083186224624128396979090506110657212699336152547431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P06AtanShifted.hi) = N3.frac (2430399041192968996399638164853882500549807142046172362811970709221461900373483098881378680421449583240266743346512459443083186224624128396979090506110657212699336152547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (396916996215122610226746630422260942958224260084594453011892561643250552565932050439164739415317251674677138786643685955365433218682517436186199796426113230831545564627047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2430399041194606018929343892994699422300174772981656298916034885519178900669644009429799020488175379447031269007822045342200492172308091341451601429058462929877501248700313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P06AtanShifted.lo) = N3.frac (2430399041194606018929343892994699422300174772981656298916034885519178900669644009429799020488175379447031269007822045342200492172308091341451601429058462929877501248700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082P06AtanPositive.lo = N3.frac (2430399041192968996399638164853882500549807142046172362811970709221461900373483098881378680421449583240266743346512459443083186224624128396979090506110657212699336152547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3978638976f1c039
  have hBridge46 : q11EdgeS005G035082P06AtanPositive.hi = N3.frac (2430399041194606018929343892994699422300174772981656298916034885519178900669644009429799020488175379447031269007822045342200492172308091341451601429058462929877501248700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a197d7491834a947
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2430399041192968996399638164853882500549807142046172362811970709221461900373483098881378680421449583240266743346512459443083186224624128396979090506110657212699336152547431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2430399041192968996399638164853882500549807142046172362811970709221461900373483098881378680421449583240266743346512459443083186224624128396979090506110657212699336152547431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P06AtanShifted.hi) = q11EdgeS005G035082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2430399041194606018929343892994699422300174772981656298916034885519178900669644009429799020488175379447031269007822045342200492172308091341451601429058462929877501248700313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2430399041194606018929343892994699422300174772981656298916034885519178900669644009429799020488175379447031269007822045342200492172308091341451601429058462929877501248700313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P06AtanShifted.lo) = q11EdgeS005G035082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082P06AtanValue_exact : atanI q11EdgeS005G035082P06AtanArgument = q11EdgeS005G035082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082P06AtanArgument q11EdgeS005G035082P06AtanMagnitude q11EdgeS005G035082P06AtanPositive q11EdgeS005G035082P06AtanValue
    q11EdgeS005G035082P06AtanMagnitude_exact q11EdgeS005G035082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P06AtanArgument = N3.frac (-287869892118066054231) (64530070013750000000) := by simp only [q11EdgeS005G035082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-287869892118066054231 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G035082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P06AtanPositive.lo = N3.frac (2430399041192968996399638164853882500549807142046172362811970709221461900373483098881378680421449583240266743346512459443083186224624128396979090506110657212699336152547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3978638976f1c039
  have hBridge10 : q11EdgeS005G035082P06AtanPositive.hi = N3.frac (2430399041194606018929343892994699422300174772981656298916034885519178900669644009429799020488175379447031269007822045342200492172308091341451601429058462929877501248700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a197d7491834a947
  have hBridge11 : (-q11EdgeS005G035082P06AtanPositive.hi) = N3.frac (-2430399041194606018929343892994699422300174772981656298916034885519178900669644009429799020488175379447031269007822045342200492172308091341451601429058462929877501248700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2430399041194606018929343892994699422300174772981656298916034885519178900669644009429799020488175379447031269007822045342200492172308091341451601429058462929877501248700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1484646067028 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-2430399041194606018929343892994699422300174772981656298916034885519178900669644009429799020488175379447031269007822045342200492172308091341451601429058462929877501248700313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1146905002242800831835614327382495855671736360970689817432288470817080589847774416443677685341406946752596299771667697914553886583107786254261003580362457762046248969306112 rfl
  have hInt14 : (-2430399041194606018929343892994699422300174772981656298916034885519178900669644009429799020488175379447031269007822045342200492172308091341451601429058462929877501248700313 : Int) * 1099511627776 < ((-1484646067028 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 653020289904192704965461476982728800231567361734508588845480812335877745833970765742807926338529000010852072866588447088011925442153536134498560937013542237953751030693887 rfl
  have hBridge15 : (rdn (-q11EdgeS005G035082P06AtanPositive.hi)) = N3.frac (-1484646067028) 1099511627776 := root129_rdn_cert (-1484646067028 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G035082P06AtanPositive.lo) = N3.frac (-2430399041192968996399638164853882500549807142046172362811970709221461900373483098881378680421449583240266743346512459443083186224624128396979090506110657212699336152547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2430399041192968996399638164853882500549807142046172362811970709221461900373483098881378680421449583240266743346512459443083186224624128396979090506110657212699336152547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1484646067026 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-2430399041192968996399638164853882500549807142046172362811970709221461900373483098881378680421449583240266743346512459443083186224624128396979090506110657212699336152547431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1146905016438537757415482303169604216063188862344669621425975375883879094882006206490344715610780872188173582944377137021788468845282850441783415444949848037969092142956543 rfl
  have hInt19 : (-2430399041192968996399638164853882500549807142046172362811970709221461900373483098881378680421449583240266743346512459443083186224624128396979090506110657212699336152547431 : Int) * 1099511627776 ≤ (-1484646067026 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 653020275708455779385593501195620439840114860360528784851793907269079240799738975696140896069155074575274789693879007980777343179978471946976149072426151962030907857043456 rfl
  have hBridge20 : (rup (-q11EdgeS005G035082P06AtanPositive.lo)) = N3.frac (-1484646067026) 1099511627776 := root129_rup_cert (-1484646067026 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P06AtanValue.lo = N3.frac (-371161516757) (274877906944) := by simp only [q11EdgeS005G035082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G035082P06AtanValue.hi = N3.frac (-742323033513) (549755813888) := by simp only [q11EdgeS005G035082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1484646067028 : Int) * 274877906944 = (-371161516757 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G035082P06AtanPositive.hi)) = q11EdgeS005G035082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1484646067026 : Int) * 549755813888 = (-742323033513 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G035082P06AtanPositive.lo)) = q11EdgeS005G035082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G035082P06 : EV := ⟨⟨((689381828263 : Rat) / 1099511627776), ((689381828279 : Rat) / 1099511627776)⟩, ⟨((301429885947 : Rat) / 2199023255552), ((301429885973 : Rat) / 2199023255552)⟩, ⟨((-371161516757 : Rat) / 274877906944), ((-742323033513 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G035082P06AtU_exact : edge q11EdgeS005G035082P06U q11EdgeS005G035082Y = q11EdgeS005G035082P06 := by
  refine q11Edge082_exact q11EdgeS005G035082P06U q11EdgeS005G035082Y q11EdgeS005G035082P06LogArgument q11EdgeS005G035082P06AtanArgument q11EdgeS005G035082P06LogValue q11EdgeS005G035082P06AtanValue q11EdgeS005G035082P06
    q11EdgeS005G035082P06LogArgument_exact q11EdgeS005G035082P06AtanArgument_exact q11EdgeS005G035082P06LogValue_exact q11EdgeS005G035082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P06U = N3.frac (-287869892118066054231) (257224193286442405000) := by simp only [q11EdgeS005G035082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-287869892118066054231 : Int) * 1 < (0 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G035082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082P06LogValue.lo = N3.frac (301429885947) (1099511627776) := by simp only [q11EdgeS005G035082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082P06LogValue.hi = N3.frac (301429885973) (1099511627776) := by simp only [q11EdgeS005G035082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (301429885947 : Int) * (2199023255552 : Int) = (301429885947 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.lo) = N3.frac (301429885947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (301429885973 : Int) * (2199023255552 : Int) = (301429885973 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.hi) = N3.frac (301429885973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082P06AtanValue.lo = N3.frac (-371161516757) (274877906944) := by simp only [q11EdgeS005G035082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082P06AtanValue.hi = N3.frac (-742323033513) (549755813888) := by simp only [q11EdgeS005G035082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((301429885973 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1897593369579 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1897593369579) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-287869892118066054231 : Int) * (-1897593369579 : Int) * (565641982927489479507244482560000 : Int) = (546259998584664177149100239638749 : Int) * 257224193286442405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.hi) - (1 : Rat))) = N3.frac (546259998584664177149100239638749) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (883815598324202311730069504 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (-371161516757 : Int) * (883815598324202311730069504 : Int) = (-299388483284235673067609375 : Int) * 51444838657288481 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082P06AtanValue.lo) = N3.frac (-299388483284235673067609375) (883815598324202311730069504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (883815598324202311730069504 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (565641982927489479507244482560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((546259998584664177149100239638749 : Int) * 883815598324202311730069504 + (-299388483284235673067609375 : Int) * 565641982927489479507244482560000) * (565641982927489479507244482560000 : Int) = (354651369282753346385830239638749 : Int) * 565641982927489479507244482560000 * 883815598324202311730069504 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P06AtanValue.lo)) = N3.frac (354651369282753346385830239638749) (565641982927489479507244482560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((301429885947 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1897593369605 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1897593369605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (113128396585497895901448896512000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-287869892118066054231 : Int) * (-1897593369605 : Int) * (113128396585497895901448896512000 : Int) = (109251999718429758868833991409751 : Int) * 257224193286442405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.lo) - (1 : Rat))) = N3.frac (109251999718429758868833991409751) (113128396585497895901448896512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (-742323033513 : Int) * (1767631196648404623460139008 : Int) = (-598776966567664720260046875 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082P06AtanValue.hi) = N3.frac (-598776966567664720260046875) (1767631196648404623460139008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (113128396585497895901448896512000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (113128396585497895901448896512000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((109251999718429758868833991409751 : Int) * 1767631196648404623460139008 + (-598776966567664720260046875 : Int) * 113128396585497895901448896512000) * (113128396585497895901448896512000 : Int) = (70930273858099216772190991409751 : Int) * 113128396585497895901448896512000 * 1767631196648404623460139008 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P06AtanValue.hi)) = N3.frac (70930273858099216772190991409751) (113128396585497895901448896512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (565641982927489479507244482560000 : Nat) := by decide +kernel
  have hInt79 : (689381828263 : Int) * 565641982927489479507244482560000 ≤ (354651369282753346385830239638749 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (354651369282753346385830239638749 : Int) * 1099511627776 < ((689381828263 : Int)+1) * 565641982927489479507244482560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P06AtanValue.lo))) = N3.frac (689381828263) 1099511627776 := root129_rdn_cert (689381828263 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (113128396585497895901448896512000 : Nat) := by decide +kernel
  have hInt83 : ((689381828279 : Int)-1) * 113128396585497895901448896512000 < (70930273858099216772190991409751 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (70930273858099216772190991409751 : Int) * 1099511627776 ≤ (689381828279 : Int) * 113128396585497895901448896512000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P06AtanValue.hi))) = N3.frac (689381828279) 1099511627776 := root129_rup_cert (689381828279 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082P06.g.lo = N3.frac (689381828263) (1099511627776) := by simp only [q11EdgeS005G035082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (689381828263 : Int) * 1099511627776 = (689381828263 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P06AtanValue.lo))) = q11EdgeS005G035082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082P06.g.hi = N3.frac (689381828279) (1099511627776) := by simp only [q11EdgeS005G035082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (689381828279 : Int) * 1099511627776 = (689381828279 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P06AtanValue.hi))) = q11EdgeS005G035082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082P06.l.lo = N3.frac (301429885947) (2199023255552) := by simp only [q11EdgeS005G035082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (301429885947 : Int) * 2199023255552 = (301429885947 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.lo) = q11EdgeS005G035082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082P06.l.hi = N3.frac (301429885973) (2199023255552) := by simp only [q11EdgeS005G035082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (301429885973 : Int) * 2199023255552 = (301429885973 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P06LogValue.hi) = q11EdgeS005G035082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082P06.a.lo = N3.frac (-371161516757) (274877906944) := by simp only [q11EdgeS005G035082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-371161516757 : Int) * 274877906944 = (-371161516757 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082P06AtanValue.lo = q11EdgeS005G035082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082P06.a.hi = N3.frac (-742323033513) (549755813888) := by simp only [q11EdgeS005G035082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-742323033513 : Int) * 549755813888 = (-742323033513 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082P06AtanValue.hi = q11EdgeS005G035082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082P06_exact : edge (q11EdgeS005G035082X - pinnedEdge 6) q11EdgeS005G035082Y = q11EdgeS005G035082P06 := by
  rw [q11EdgeS005G035082P06U_exact]
  exact q11EdgeS005G035082P06AtU_exact

end Li2Lean.P0.Q11Data
end
