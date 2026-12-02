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

def q11EdgeS005G035082E2U : Rat := ((-545094085404508459231 : Rat) / 257224193286442405000)
def q11EdgeS005G035082E2LogArgument : Rat := ((301291691878957039007379653359437589111361 : Rat) / 66164285611861082016257581382184025000000)
def q11EdgeS005G035082E2AtanArgument : Rat := ((-545094085404508459231 : Rat) / 64530070013750000000)
theorem q11EdgeS005G035082E2U_exact : q11EdgeS005G035082X - 2 = q11EdgeS005G035082E2U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 1 - (2 : Int) * 257224193286442405000) * (257224193286442405000 : Int) = (-545094085404508459231 : Int) * 257224193286442405000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X - (2 : Rat)) = N3.frac (-545094085404508459231) (257224193286442405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082E2U = N3.frac (-545094085404508459231) (257224193286442405000) := by simp only [q11EdgeS005G035082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-545094085404508459231 : Int) * 257224193286442405000 = (-545094085404508459231 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X - (2 : Rat)) = q11EdgeS005G035082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082E2LogArgument_exact : q11EdgeS005G035082E2U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082E2LogArgument := by
  have hBridge1 : q11EdgeS005G035082E2U = N3.frac (-545094085404508459231) (257224193286442405000) := by simp only [q11EdgeS005G035082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-545094085404508459231 : Int) * (-545094085404508459231 : Int) * (66164285611861082016257581382184025000000 : Int) = (297127561942977562082190590859437589111361 : Int) * 257224193286442405000 * 257224193286442405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E2U * q11EdgeS005G035082E2U) = N3.frac (297127561942977562082190590859437589111361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2U ^ 2) = (q11EdgeS005G035082E2U * q11EdgeS005G035082E2U) := pow_two q11EdgeS005G035082E2U
  have hBridge8 : (q11EdgeS005G035082E2U ^ 2) = N3.frac (297127561942977562082190590859437589111361) (66164285611861082016257581382184025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((297127561942977562082190590859437589111361 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 66164285611861082016257581382184025000000) * (66164285611861082016257581382184025000000 : Int) = (301291691878957039007379653359437589111361 : Int) * 66164285611861082016257581382184025000000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082E2U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (301291691878957039007379653359437589111361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082E2LogArgument = N3.frac (301291691878957039007379653359437589111361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (301291691878957039007379653359437589111361 : Int) * 66164285611861082016257581382184025000000 = (301291691878957039007379653359437589111361 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082E2U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082E2AtanArgument_exact : q11EdgeS005G035082E2U / q11EdgeS005G035082Y = q11EdgeS005G035082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G035082E2U = N3.frac (-545094085404508459231) (257224193286442405000) := by simp only [q11EdgeS005G035082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-545094085404508459231 : Int) * 51444838657288481 * (64530070013750000000 : Int) = (-545094085404508459231 : Int) * 257224193286442405000 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E2U / q11EdgeS005G035082Y) = N3.frac (-545094085404508459231) (64530070013750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082E2AtanArgument = N3.frac (-545094085404508459231) (64530070013750000000) := by simp only [q11EdgeS005G035082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-545094085404508459231 : Int) * 64530070013750000000 = (-545094085404508459231 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082E2U / q11EdgeS005G035082Y) = q11EdgeS005G035082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082E2LogK : Int := 2
def q11EdgeS005G035082E2LogDown : Rat := ((625854483861 : Rat) / 549755813888)
def q11EdgeS005G035082E2LogUp : Rat := ((1251708967723 : Rat) / 1099511627776)
def q11EdgeS005G035082E2LogY : Rat := ((76098669973 : Rat) / 1175610297749)
theorem q11EdgeS005G035082E2LogK_exact : logRed q11EdgeS005G035082E2LogArgument = q11EdgeS005G035082E2LogK := by
  have hBridge1 : q11EdgeS005G035082E2LogArgument = N3.frac (301291691878957039007379653359437589111361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66164285611861082016257581382184025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2586439300630635585173323778943577042241 : Int) * 301291691878957039007379653359437589111361 + (-11777844582206637028239576911809839350718 : Int) * 66164285611861082016257581382184025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082E2LogArgument.num = (301291691878957039007379653359437589111361 : Int) ∧ q11EdgeS005G035082E2LogArgument.den = (66164285611861082016257581382184025000000 : Nat) := N3.canonical hInt2 (2586439300630635585173323778943577042241) (-11777844582206637028239576911809839350718) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 301291691878957039007379653359437589111361 := by decide +kernel
  have hInt6 : (301291691878957039007379653359437589111361 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 301291691878957039007379653359437589111361 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 66164285611861082016257581382184025000000 := by decide +kernel
  have hInt9 : (66164285611861082016257581382184025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 66164285611861082016257581382184025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (264657142447444328065030325528736100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (301291691878957039007379653359437589111361 : Int) * 1 * (264657142447444328065030325528736100000000 : Int) = (301291691878957039007379653359437589111361 : Int) * 66164285611861082016257581382184025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082E2LogArgument / pow2z (2 : Int)) = N3.frac (301291691878957039007379653359437589111361) (264657142447444328065030325528736100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (264657142447444328065030325528736100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (301291691878957039007379653359437589111361 : Int) * 3 ≤ (4 : Int) * 264657142447444328065030325528736100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G035082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (264657142447444328065030325528736100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 264657142447444328065030325528736100000000 ≤ (301291691878957039007379653359437589111361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 301291691878957039007379653359437589111361 : Int) - (Nat.log2 66164285611861082016257581382184025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G035082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G035082E2LogDown_exact : rdn (q11EdgeS005G035082E2LogArgument / pow2z q11EdgeS005G035082E2LogK) = q11EdgeS005G035082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G035082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G035082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E2LogArgument = N3.frac (301291691878957039007379653359437589111361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (264657142447444328065030325528736100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (301291691878957039007379653359437589111361 : Int) * 1 * (264657142447444328065030325528736100000000 : Int) = (301291691878957039007379653359437589111361 : Int) * 66164285611861082016257581382184025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E2LogArgument / pow2z q11EdgeS005G035082E2LogK) = N3.frac (301291691878957039007379653359437589111361) (264657142447444328065030325528736100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (264657142447444328065030325528736100000000 : Nat) := by decide +kernel
  have hInt17 : (1251708967722 : Int) * 264657142447444328065030325528736100000000 ≤ (301291691878957039007379653359437589111361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (301291691878957039007379653359437589111361 : Int) * 1099511627776 < ((1251708967722 : Int)+1) * 264657142447444328065030325528736100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G035082E2LogArgument / pow2z q11EdgeS005G035082E2LogK)) = N3.frac (1251708967722) 1099511627776 := root129_rdn_cert (1251708967722 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082E2LogDown = N3.frac (625854483861) (549755813888) := by simp only [q11EdgeS005G035082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1251708967722 : Int) * 549755813888 = (625854483861 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G035082E2LogArgument / pow2z q11EdgeS005G035082E2LogK)) = q11EdgeS005G035082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082E2LogUp_exact : rup (q11EdgeS005G035082E2LogArgument / pow2z q11EdgeS005G035082E2LogK) = q11EdgeS005G035082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G035082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G035082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E2LogArgument = N3.frac (301291691878957039007379653359437589111361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (264657142447444328065030325528736100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (301291691878957039007379653359437589111361 : Int) * 1 * (264657142447444328065030325528736100000000 : Int) = (301291691878957039007379653359437589111361 : Int) * 66164285611861082016257581382184025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E2LogArgument / pow2z q11EdgeS005G035082E2LogK) = N3.frac (301291691878957039007379653359437589111361) (264657142447444328065030325528736100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (264657142447444328065030325528736100000000 : Nat) := by decide +kernel
  have hInt17 : ((1251708967723 : Int)-1) * 264657142447444328065030325528736100000000 < (301291691878957039007379653359437589111361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (301291691878957039007379653359437589111361 : Int) * 1099511627776 ≤ (1251708967723 : Int) * 264657142447444328065030325528736100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G035082E2LogArgument / pow2z q11EdgeS005G035082E2LogK)) = N3.frac (1251708967723) 1099511627776 := root129_rup_cert (1251708967723 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082E2LogUp = N3.frac (1251708967723) (1099511627776) := by simp only [q11EdgeS005G035082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1251708967723 : Int) * 1099511627776 = (1251708967723 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G035082E2LogArgument / pow2z q11EdgeS005G035082E2LogK)) = q11EdgeS005G035082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082E2LogY_exact : logCoordinate q11EdgeS005G035082E2LogDown = q11EdgeS005G035082E2LogY := by
  have hBridge1 : q11EdgeS005G035082E2LogDown = N3.frac (625854483861) (549755813888) := by simp only [q11EdgeS005G035082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((625854483861 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (76098669973 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082E2LogDown - (1 : Rat)) = N3.frac (76098669973) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((625854483861 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1175610297749 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082E2LogDown + (1 : Rat)) = N3.frac (1175610297749) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76098669973 : Int) * 549755813888 * (1175610297749 : Int) = (76098669973 : Int) * 549755813888 * (1175610297749 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082E2LogDown - (1 : Rat)) / (q11EdgeS005G035082E2LogDown + (1 : Rat))) = N3.frac (76098669973) (1175610297749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082E2LogDown = ((q11EdgeS005G035082E2LogDown - (1 : Rat)) / (q11EdgeS005G035082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082E2LogDown = N3.frac (76098669973) (1175610297749) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (76098669973 : Int) * 1175610297749 = (76098669973 : Int) * 1175610297749 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082E2LogDown = q11EdgeS005G035082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082E2LogH0 : Rat := ((17496240612877276693409757611043634374259176688497030886699126118463734177119905767477766593080778076591371852456080536228748 : Rat) / 17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465)
def q11EdgeS005G035082E2LogH1 : Rat := ((4224572689543149242919006318902449406457687479174444483620390465582152195795013640226140492762631427 : Rat) / 12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465)
def q11EdgeS005G035082E2LogH2 : Rat := ((1834913695736230150405761160372854740918134126780633200004775100165525878368 : Rat) / 9147102140779821349316832907217386798717281608491267359270682652306439468465)
def q11EdgeS005G035082E2LogH3 : Rat := ((189717161039443582372859771221448265911174369534015 : Rat) / 1323691442098209221831295249952810431135357848262693)
def q11EdgeS005G035082E2LogH4 : Rat := ((15254774362053352925523572 : Rat) / 136823897645175751012233099)
def q11EdgeS005G035082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082E2LogP1 : Rat := ((5791007571659571820729 : Rat) / 1382059572173492434467001)
def q11EdgeS005G035082E2LogP2 : Rat := ((33535768695018490856354822465217768114091441 : Rat) / 1910088661036376943479502525184430636558957934001)
def q11EdgeS005G035082E2LogP3 : Rat := ((194205890434276118551864996684884767965869162205792823341965280489 : Rat) / 2639856317685374126786964763987701817811625283835863595749114762570401001)
def q11EdgeS005G035082E2LogP4 : Rat := ((1124647781965782213188375935994434243234979583409980317075855067613559072864232909456481 : Rat) / 3648438693019739295525394600568206706548458082587956319999874219032068135892534881254666271868001)
def q11EdgeS005G035082E2LogP5 : Rat := ((6512843820813988044741023479667320468797800860578382747958119918052611949362909992426698243129783174959194649 : Rat) / 5042359619176076789181006275297464006472582343275620395833715237278413589516458481093928381209447810000467623833062335001)
def q11EdgeS005G035082E2LogP6 : Rat := ((37715927879370060406816652826543692965854447724565425279724104225457554836475361932189958683783598063068090432576513953920444079121 : Rat) / 6968841378023382925683593384607691959365852599162772055787428406228175446619160654164588439995686527252636216300723136075825454542710825941802001)
theorem q11EdgeS005G035082E2LogH6_exact : hsum (q11EdgeS005G035082E2LogY ^ 2) 6 0 = q11EdgeS005G035082E2LogH6 := by
  have hBridge1 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge8 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082E2LogH5_exact : hsum (q11EdgeS005G035082E2LogY ^ 2) 5 1 = q11EdgeS005G035082E2LogH5 := by
  have hBridge1 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge8 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5791007571659571820729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1382059572173492434467001 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH6)) = q11EdgeS005G035082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082E2LogY ^ 2) 5 0 q11EdgeS005G035082E2LogH6 q11EdgeS005G035082E2LogH5 q11EdgeS005G035082E2LogH6_exact hBridge32
theorem q11EdgeS005G035082E2LogH4_exact : hsum (q11EdgeS005G035082E2LogY ^ 2) 4 2 = q11EdgeS005G035082E2LogH4 := by
  have hBridge1 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge8 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E2LogH4 = N3.frac (15254774362053352925523572) (136823897645175751012233099) := by simp only [q11EdgeS005G035082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15202655293908416779137011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5791007571659571820729 : Int) * (1 : Int) * (15202655293908416779137011 : Int) = (5791007571659571820729 : Int) * 1382059572173492434467001 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH5) = N3.frac (5791007571659571820729) (15202655293908416779137011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15202655293908416779137011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (136823897645175751012233099 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15202655293908416779137011 + (5791007571659571820729 : Int) * 9) * (136823897645175751012233099 : Int) = (15254774362053352925523572 : Int) * 9 * 15202655293908416779137011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH5)) = N3.frac (15254774362053352925523572) (136823897645175751012233099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136823897645175751012233099 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (136823897645175751012233099 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15254774362053352925523572 : Int) * 136823897645175751012233099 = (15254774362053352925523572 : Int) * 136823897645175751012233099 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH5)) = q11EdgeS005G035082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082E2LogY ^ 2) 4 1 q11EdgeS005G035082E2LogH5 q11EdgeS005G035082E2LogH4 q11EdgeS005G035082E2LogH5_exact hBridge32
theorem q11EdgeS005G035082E2LogH3_exact : hsum (q11EdgeS005G035082E2LogY ^ 2) 3 3 = q11EdgeS005G035082E2LogH3 := by
  have hBridge1 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge8 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E2LogH3 = N3.frac (189717161039443582372859771221448265911174369534015) (1323691442098209221831295249952810431135357848262693) := by simp only [q11EdgeS005G035082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082E2LogH4 = N3.frac (15254774362053352925523572) (136823897645175751012233099) := by simp only [q11EdgeS005G035082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (136823897645175751012233099 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (189098777442601317404470749993258633019336835466099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5791007571659571820729 : Int) * (15254774362053352925523572 : Int) * (189098777442601317404470749993258633019336835466099 : Int) = (88340513834609281198431604027090413119647723988 : Int) * 1382059572173492434467001 * 136823897645175751012233099 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH4) = N3.frac (88340513834609281198431604027090413119647723988) (189098777442601317404470749993258633019336835466099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (189098777442601317404470749993258633019336835466099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1323691442098209221831295249952810431135357848262693 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 189098777442601317404470749993258633019336835466099 + (88340513834609281198431604027090413119647723988 : Int) * 7) * (1323691442098209221831295249952810431135357848262693 : Int) = (189717161039443582372859771221448265911174369534015 : Int) * 7 * 189098777442601317404470749993258633019336835466099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH4)) = N3.frac (189717161039443582372859771221448265911174369534015) (1323691442098209221831295249952810431135357848262693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1323691442098209221831295249952810431135357848262693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1323691442098209221831295249952810431135357848262693 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (189717161039443582372859771221448265911174369534015 : Int) * 1323691442098209221831295249952810431135357848262693 = (189717161039443582372859771221448265911174369534015 : Int) * 1323691442098209221831295249952810431135357848262693 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH4)) = q11EdgeS005G035082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082E2LogY ^ 2) 3 2 q11EdgeS005G035082E2LogH4 q11EdgeS005G035082E2LogH3 q11EdgeS005G035082E2LogH4_exact hBridge32
theorem q11EdgeS005G035082E2LogH2_exact : hsum (q11EdgeS005G035082E2LogY ^ 2) 2 4 = q11EdgeS005G035082E2LogH2 := by
  have hBridge1 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge8 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E2LogH2 = N3.frac (1834913695736230150405761160372854740918134126780633200004775100165525878368) (9147102140779821349316832907217386798717281608491267359270682652306439468465) := by simp only [q11EdgeS005G035082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082E2LogH3 = N3.frac (189717161039443582372859771221448265911174369534015) (1323691442098209221831295249952810431135357848262693) := by simp only [q11EdgeS005G035082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1323691442098209221831295249952810431135357848262693 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1829420428155964269863366581443477359743456321698253471854136530461287893693 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5791007571659571820729 : Int) * (189717161039443582372859771221448265911174369534015 : Int) * (1829420428155964269863366581443477359743456321698253471854136530461287893693 : Int) = (1098653516053176108478915785875476234935561016475945630127713940847596935 : Int) * 1382059572173492434467001 * 1323691442098209221831295249952810431135357848262693 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH3) = N3.frac (1098653516053176108478915785875476234935561016475945630127713940847596935) (1829420428155964269863366581443477359743456321698253471854136530461287893693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1829420428155964269863366581443477359743456321698253471854136530461287893693 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9147102140779821349316832907217386798717281608491267359270682652306439468465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1829420428155964269863366581443477359743456321698253471854136530461287893693 + (1098653516053176108478915785875476234935561016475945630127713940847596935 : Int) * 5) * (9147102140779821349316832907217386798717281608491267359270682652306439468465 : Int) = (1834913695736230150405761160372854740918134126780633200004775100165525878368 : Int) * 5 * 1829420428155964269863366581443477359743456321698253471854136530461287893693 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH3)) = N3.frac (1834913695736230150405761160372854740918134126780633200004775100165525878368) (9147102140779821349316832907217386798717281608491267359270682652306439468465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9147102140779821349316832907217386798717281608491267359270682652306439468465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9147102140779821349316832907217386798717281608491267359270682652306439468465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1834913695736230150405761160372854740918134126780633200004775100165525878368 : Int) * 9147102140779821349316832907217386798717281608491267359270682652306439468465 = (1834913695736230150405761160372854740918134126780633200004775100165525878368 : Int) * 9147102140779821349316832907217386798717281608491267359270682652306439468465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH3)) = q11EdgeS005G035082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082E2LogY ^ 2) 2 3 q11EdgeS005G035082E2LogH3 q11EdgeS005G035082E2LogH2 q11EdgeS005G035082E2LogH3_exact hBridge32
theorem q11EdgeS005G035082E2LogH1_exact : hsum (q11EdgeS005G035082E2LogY ^ 2) 1 5 = q11EdgeS005G035082E2LogH1 := by
  have hBridge1 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge8 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E2LogH1 = N3.frac (4224572689543149242919006318902449406457687479174444483620390465582152195795013640226140492762631427) (12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465) := by simp only [q11EdgeS005G035082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082E2LogH2 = N3.frac (1834913695736230150405761160372854740918134126780633200004775100165525878368) (9147102140779821349316832907217386798717281608491267359270682652306439468465) := by simp only [q11EdgeS005G035082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9147102140779821349316832907217386798717281608491267359270682652306439468465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5791007571659571820729 : Int) * (1834913695736230150405761160372854740918134126780633200004775100165525878368 : Int) * (12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 : Int) = (10625999105350356587175555246170660394218393785354934020535742600113498839135852377000948755090272 : Int) * 1382059572173492434467001 * 9147102140779821349316832907217386798717281608491267359270682652306439468465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH2) = N3.frac (10625999105350356587175555246170660394218393785354934020535742600113498839135852377000948755090272) (12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 + (10625999105350356587175555246170660394218393785354934020535742600113498839135852377000948755090272 : Int) * 3) * (12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 : Int) = (4224572689543149242919006318902449406457687479174444483620390465582152195795013640226140492762631427 : Int) * 3 * 12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH2)) = N3.frac (4224572689543149242919006318902449406457687479174444483620390465582152195795013640226140492762631427) (12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4224572689543149242919006318902449406457687479174444483620390465582152195795013640226140492762631427 : Int) * 12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 = (4224572689543149242919006318902449406457687479174444483620390465582152195795013640226140492762631427 : Int) * 12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH2)) = q11EdgeS005G035082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082E2LogY ^ 2) 1 4 q11EdgeS005G035082E2LogH2 q11EdgeS005G035082E2LogH1 q11EdgeS005G035082E2LogH2_exact hBridge32
theorem q11EdgeS005G035082E2LogH0_exact : hsum (q11EdgeS005G035082E2LogY ^ 2) 0 6 = q11EdgeS005G035082E2LogH0 := by
  have hBridge1 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge8 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082E2LogH0 = N3.frac (17496240612877276693409757611043634374259176688497030886699126118463734177119905767477766593080778076591371852456080536228748) (17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465) := by simp only [q11EdgeS005G035082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082E2LogH1 = N3.frac (4224572689543149242919006318902449406457687479174444483620390465582152195795013640226140492762631427) (12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465) := by simp only [q11EdgeS005G035082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5791007571659571820729 : Int) * (4224572689543149242919006318902449406457687479174444483620390465582152195795013640226140492762631427 : Int) * (17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 : Int) = (24464532432170618897570867137921591831678869047006215135302821294031089445377130487304752190041414939751535874519545450283 : Int) * 1382059572173492434467001 * 12641840071313396658995492290968836238190407256167268648799564168946116090867633363547418632022623465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH1) = N3.frac (24464532432170618897570867137921591831678869047006215135302821294031089445377130487304752190041414939751535874519545450283) (17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 + (24464532432170618897570867137921591831678869047006215135302821294031089445377130487304752190041414939751535874519545450283 : Int) * 1) * (17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 : Int) = (17496240612877276693409757611043634374259176688497030886699126118463734177119905767477766593080778076591371852456080536228748 : Int) * 1 * 17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH1)) = N3.frac (17496240612877276693409757611043634374259176688497030886699126118463734177119905767477766593080778076591371852456080536228748) (17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17496240612877276693409757611043634374259176688497030886699126118463734177119905767477766593080778076591371852456080536228748 : Int) * 17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 = (17496240612877276693409757611043634374259176688497030886699126118463734177119905767477766593080778076591371852456080536228748 : Int) * 17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082E2LogY ^ 2) * q11EdgeS005G035082E2LogH1)) = q11EdgeS005G035082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082E2LogY ^ 2) 0 5 q11EdgeS005G035082E2LogH1 q11EdgeS005G035082E2LogH0 q11EdgeS005G035082E2LogH1_exact hBridge32
theorem q11EdgeS005G035082E2LogP0_exact : (q11EdgeS005G035082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082E2LogP0 := by
  have hBridge1 : q11EdgeS005G035082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082E2LogP1_exact : (q11EdgeS005G035082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082E2LogP1 := by
  have hBridge1 : q11EdgeS005G035082E2LogP1 = N3.frac (5791007571659571820729) (1382059572173492434467001) := by simp only [q11EdgeS005G035082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge10 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5791007571659571820729 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1 * 1382059572173492434467001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E2LogP0 * (q11EdgeS005G035082E2LogY ^ 2)) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5791007571659571820729 : Int) * 1382059572173492434467001 = (5791007571659571820729 : Int) * 1382059572173492434467001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082E2LogP0 * (q11EdgeS005G035082E2LogY ^ 2)) = q11EdgeS005G035082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E2LogY ^ 2) 0 q11EdgeS005G035082E2LogP0 q11EdgeS005G035082E2LogP1 q11EdgeS005G035082E2LogP0_exact hBridge19
theorem q11EdgeS005G035082E2LogP2_exact : (q11EdgeS005G035082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082E2LogP2 := by
  have hBridge1 : q11EdgeS005G035082E2LogP2 = N3.frac (33535768695018490856354822465217768114091441) (1910088661036376943479502525184430636558957934001) := by simp only [q11EdgeS005G035082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E2LogP1 = N3.frac (5791007571659571820729) (1382059572173492434467001) := by simp only [q11EdgeS005G035082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge10 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge9.trans hBridge8
  have hInt11 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1910088661036376943479502525184430636558957934001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5791007571659571820729 : Int) * (5791007571659571820729 : Int) * (1910088661036376943479502525184430636558957934001 : Int) = (33535768695018490856354822465217768114091441 : Int) * 1382059572173492434467001 * 1382059572173492434467001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E2LogP1 * (q11EdgeS005G035082E2LogY ^ 2)) = N3.frac (33535768695018490856354822465217768114091441) (1910088661036376943479502525184430636558957934001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1910088661036376943479502525184430636558957934001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1910088661036376943479502525184430636558957934001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33535768695018490856354822465217768114091441 : Int) * 1910088661036376943479502525184430636558957934001 = (33535768695018490856354822465217768114091441 : Int) * 1910088661036376943479502525184430636558957934001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082E2LogP1 * (q11EdgeS005G035082E2LogY ^ 2)) = q11EdgeS005G035082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E2LogY ^ 2) 1 q11EdgeS005G035082E2LogP1 q11EdgeS005G035082E2LogP2 q11EdgeS005G035082E2LogP1_exact hBridge19
theorem q11EdgeS005G035082E2LogP3_exact : (q11EdgeS005G035082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082E2LogP3 := by
  have hBridge1 : q11EdgeS005G035082E2LogP3 = N3.frac (194205890434276118551864996684884767965869162205792823341965280489) (2639856317685374126786964763987701817811625283835863595749114762570401001) := by simp only [q11EdgeS005G035082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E2LogP2 = N3.frac (33535768695018490856354822465217768114091441) (1910088661036376943479502525184430636558957934001) := by simp only [q11EdgeS005G035082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge10 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge9.trans hBridge8
  have hInt11 : (1910088661036376943479502525184430636558957934001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2639856317685374126786964763987701817811625283835863595749114762570401001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33535768695018490856354822465217768114091441 : Int) * (5791007571659571820729 : Int) * (2639856317685374126786964763987701817811625283835863595749114762570401001 : Int) = (194205890434276118551864996684884767965869162205792823341965280489 : Int) * 1910088661036376943479502525184430636558957934001 * 1382059572173492434467001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E2LogP2 * (q11EdgeS005G035082E2LogY ^ 2)) = N3.frac (194205890434276118551864996684884767965869162205792823341965280489) (2639856317685374126786964763987701817811625283835863595749114762570401001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2639856317685374126786964763987701817811625283835863595749114762570401001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2639856317685374126786964763987701817811625283835863595749114762570401001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (194205890434276118551864996684884767965869162205792823341965280489 : Int) * 2639856317685374126786964763987701817811625283835863595749114762570401001 = (194205890434276118551864996684884767965869162205792823341965280489 : Int) * 2639856317685374126786964763987701817811625283835863595749114762570401001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082E2LogP2 * (q11EdgeS005G035082E2LogY ^ 2)) = q11EdgeS005G035082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E2LogY ^ 2) 2 q11EdgeS005G035082E2LogP2 q11EdgeS005G035082E2LogP3 q11EdgeS005G035082E2LogP2_exact hBridge19
theorem q11EdgeS005G035082E2LogP4_exact : (q11EdgeS005G035082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082E2LogP4 := by
  have hBridge1 : q11EdgeS005G035082E2LogP4 = N3.frac (1124647781965782213188375935994434243234979583409980317075855067613559072864232909456481) (3648438693019739295525394600568206706548458082587956319999874219032068135892534881254666271868001) := by simp only [q11EdgeS005G035082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E2LogP3 = N3.frac (194205890434276118551864996684884767965869162205792823341965280489) (2639856317685374126786964763987701817811625283835863595749114762570401001) := by simp only [q11EdgeS005G035082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge10 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge9.trans hBridge8
  have hInt11 : (2639856317685374126786964763987701817811625283835863595749114762570401001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3648438693019739295525394600568206706548458082587956319999874219032068135892534881254666271868001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (194205890434276118551864996684884767965869162205792823341965280489 : Int) * (5791007571659571820729 : Int) * (3648438693019739295525394600568206706548458082587956319999874219032068135892534881254666271868001 : Int) = (1124647781965782213188375935994434243234979583409980317075855067613559072864232909456481 : Int) * 2639856317685374126786964763987701817811625283835863595749114762570401001 * 1382059572173492434467001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E2LogP3 * (q11EdgeS005G035082E2LogY ^ 2)) = N3.frac (1124647781965782213188375935994434243234979583409980317075855067613559072864232909456481) (3648438693019739295525394600568206706548458082587956319999874219032068135892534881254666271868001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3648438693019739295525394600568206706548458082587956319999874219032068135892534881254666271868001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3648438693019739295525394600568206706548458082587956319999874219032068135892534881254666271868001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1124647781965782213188375935994434243234979583409980317075855067613559072864232909456481 : Int) * 3648438693019739295525394600568206706548458082587956319999874219032068135892534881254666271868001 = (1124647781965782213188375935994434243234979583409980317075855067613559072864232909456481 : Int) * 3648438693019739295525394600568206706548458082587956319999874219032068135892534881254666271868001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082E2LogP3 * (q11EdgeS005G035082E2LogY ^ 2)) = q11EdgeS005G035082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E2LogY ^ 2) 3 q11EdgeS005G035082E2LogP3 q11EdgeS005G035082E2LogP4 q11EdgeS005G035082E2LogP3_exact hBridge19
theorem q11EdgeS005G035082E2LogP5_exact : (q11EdgeS005G035082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082E2LogP5 := by
  have hBridge1 : q11EdgeS005G035082E2LogP5 = N3.frac (6512843820813988044741023479667320468797800860578382747958119918052611949362909992426698243129783174959194649) (5042359619176076789181006275297464006472582343275620395833715237278413589516458481093928381209447810000467623833062335001) := by simp only [q11EdgeS005G035082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E2LogP4 = N3.frac (1124647781965782213188375935994434243234979583409980317075855067613559072864232909456481) (3648438693019739295525394600568206706548458082587956319999874219032068135892534881254666271868001) := by simp only [q11EdgeS005G035082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge10 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge9.trans hBridge8
  have hInt11 : (3648438693019739295525394600568206706548458082587956319999874219032068135892534881254666271868001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5042359619176076789181006275297464006472582343275620395833715237278413589516458481093928381209447810000467623833062335001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1124647781965782213188375935994434243234979583409980317075855067613559072864232909456481 : Int) * (5791007571659571820729 : Int) * (5042359619176076789181006275297464006472582343275620395833715237278413589516458481093928381209447810000467623833062335001 : Int) = (6512843820813988044741023479667320468797800860578382747958119918052611949362909992426698243129783174959194649 : Int) * 3648438693019739295525394600568206706548458082587956319999874219032068135892534881254666271868001 * 1382059572173492434467001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E2LogP4 * (q11EdgeS005G035082E2LogY ^ 2)) = N3.frac (6512843820813988044741023479667320468797800860578382747958119918052611949362909992426698243129783174959194649) (5042359619176076789181006275297464006472582343275620395833715237278413589516458481093928381209447810000467623833062335001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5042359619176076789181006275297464006472582343275620395833715237278413589516458481093928381209447810000467623833062335001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5042359619176076789181006275297464006472582343275620395833715237278413589516458481093928381209447810000467623833062335001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6512843820813988044741023479667320468797800860578382747958119918052611949362909992426698243129783174959194649 : Int) * 5042359619176076789181006275297464006472582343275620395833715237278413589516458481093928381209447810000467623833062335001 = (6512843820813988044741023479667320468797800860578382747958119918052611949362909992426698243129783174959194649 : Int) * 5042359619176076789181006275297464006472582343275620395833715237278413589516458481093928381209447810000467623833062335001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082E2LogP4 * (q11EdgeS005G035082E2LogY ^ 2)) = q11EdgeS005G035082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E2LogY ^ 2) 4 q11EdgeS005G035082E2LogP4 q11EdgeS005G035082E2LogP5 q11EdgeS005G035082E2LogP4_exact hBridge19
theorem q11EdgeS005G035082E2LogP6_exact : (q11EdgeS005G035082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082E2LogP6 := by
  have hBridge1 : q11EdgeS005G035082E2LogP6 = N3.frac (37715927879370060406816652826543692965854447724565425279724104225457554836475361932189958683783598063068090432576513953920444079121) (6968841378023382925683593384607691959365852599162772055787428406228175446619160654164588439995686527252636216300723136075825454542710825941802001) := by simp only [q11EdgeS005G035082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082E2LogP5 = N3.frac (6512843820813988044741023479667320468797800860578382747958119918052611949362909992426698243129783174959194649) (5042359619176076789181006275297464006472582343275620395833715237278413589516458481093928381209447810000467623833062335001) := by simp only [q11EdgeS005G035082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge10 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge9.trans hBridge8
  have hInt11 : (5042359619176076789181006275297464006472582343275620395833715237278413589516458481093928381209447810000467623833062335001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6968841378023382925683593384607691959365852599162772055787428406228175446619160654164588439995686527252636216300723136075825454542710825941802001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6512843820813988044741023479667320468797800860578382747958119918052611949362909992426698243129783174959194649 : Int) * (5791007571659571820729 : Int) * (6968841378023382925683593384607691959365852599162772055787428406228175446619160654164588439995686527252636216300723136075825454542710825941802001 : Int) = (37715927879370060406816652826543692965854447724565425279724104225457554836475361932189958683783598063068090432576513953920444079121 : Int) * 5042359619176076789181006275297464006472582343275620395833715237278413589516458481093928381209447810000467623833062335001 * 1382059572173492434467001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082E2LogP5 * (q11EdgeS005G035082E2LogY ^ 2)) = N3.frac (37715927879370060406816652826543692965854447724565425279724104225457554836475361932189958683783598063068090432576513953920444079121) (6968841378023382925683593384607691959365852599162772055787428406228175446619160654164588439995686527252636216300723136075825454542710825941802001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6968841378023382925683593384607691959365852599162772055787428406228175446619160654164588439995686527252636216300723136075825454542710825941802001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6968841378023382925683593384607691959365852599162772055787428406228175446619160654164588439995686527252636216300723136075825454542710825941802001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37715927879370060406816652826543692965854447724565425279724104225457554836475361932189958683783598063068090432576513953920444079121 : Int) * 6968841378023382925683593384607691959365852599162772055787428406228175446619160654164588439995686527252636216300723136075825454542710825941802001 = (37715927879370060406816652826543692965854447724565425279724104225457554836475361932189958683783598063068090432576513953920444079121 : Int) * 6968841378023382925683593384607691959365852599162772055787428406228175446619160654164588439995686527252636216300723136075825454542710825941802001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082E2LogP5 * (q11EdgeS005G035082E2LogY ^ 2)) = q11EdgeS005G035082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E2LogY ^ 2) 5 q11EdgeS005G035082E2LogP5 q11EdgeS005G035082E2LogP6 q11EdgeS005G035082E2LogP5_exact hBridge19
def q11EdgeS005G035082E2LogPositive : QI := ⟨((208348938627 : Rat) / 137438953472), ((833395754509 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082E2LogPositive_exact : logPos q11EdgeS005G035082E2LogArgument q11EdgeS005G035082E2LogK = q11EdgeS005G035082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082E2LogArgument q11EdgeS005G035082E2LogK q11EdgeS005G035082E2LogDown q11EdgeS005G035082E2LogUp q11EdgeS005G035082E2LogY q11EdgeS005G035082E2LogH0 q11EdgeS005G035082E2LogP6 q11EdgeS005G035082E2LogPositive
    q11EdgeS005G035082E2LogDown_exact q11EdgeS005G035082E2LogUp_exact q11EdgeS005G035082E2LogY_exact q11EdgeS005G035082E2LogH0_exact q11EdgeS005G035082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E2LogDown = N3.frac (625854483861) (549755813888) := by simp only [q11EdgeS005G035082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082E2LogUp = N3.frac (1251708967723) (1099511627776) := by simp only [q11EdgeS005G035082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082E2LogY = N3.frac (76098669973) (1175610297749) := by simp only [q11EdgeS005G035082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082E2LogH0 = N3.frac (17496240612877276693409757611043634374259176688497030886699126118463734177119905767477766593080778076591371852456080536228748) (17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465) := by simp only [q11EdgeS005G035082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082E2LogP6 = N3.frac (37715927879370060406816652826543692965854447724565425279724104225457554836475361932189958683783598063068090432576513953920444079121) (6968841378023382925683593384607691959365852599162772055787428406228175446619160654164588439995686527252636216300723136075825454542710825941802001) := by simp only [q11EdgeS005G035082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (625854483861 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1175610297749 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1175610297749 ≤ (76098669973 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G035082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (76098669973 : Int) * (17496240612877276693409757611043634374259176688497030886699126118463734177119905767477766593080778076591371852456080536228748 : Int) * (20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285 : Int) = (1331440640167547133042793848500734432349227453184630578837304353836476208913848436648149836581978716180580523379376922203580364086983804 : Int) * 1175610297749 * 17471776080445106074512186743905712782427497819450024671563823297169703087674528636990461840890736661651620316581560990778465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogH0) = N3.frac (1331440640167547133042793848500734432349227453184630578837304353836476208913848436648149836581978716180580523379376922203580364086983804) (20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1331440640167547133042793848500734432349227453184630578837304353836476208913848436648149836581978716180580523379376922203580364086983804 : Int) * (20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285 : Int) = (2662881280335094266085587697001468864698454906369261157674608707672952417827696873296299673163957432361161046758753844407160728173967608 : Int) * 1 * 20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogH0)) = N3.frac (2662881280335094266085587697001468864698454906369261157674608707672952417827696873296299673163957432361161046758753844407160728173967608) (20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (6968841378023382925683593384607691959365852599162772055787428406228175446619160654164588439995686527252636216300723136075825454542710825941802001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8192641687383620666347131958242895417905763183324992004620475547296925862832962512050897432795372458579139465190473893326114206055909538723047563741213995749 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (76098669973 : Int) * (37715927879370060406816652826543692965854447724565425279724104225457554836475361932189958683783598063068090432576513953920444079121 : Int) * (8192641687383620666347131958242895417905763183324992004620475547296925862832962512050897432795372458579139465190473893326114206055909538723047563741213995749 : Int) = (2870131948417651982035414582967666105273199175345885103208115815946149250420488550223451271021753495951900653655958943450221203474630878933733 : Int) * 1175610297749 * 6968841378023382925683593384607691959365852599162772055787428406228175446619160654164588439995686527252636216300723136075825454542710825941802001 := by decide +kernel
  have hBridge31 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogP6) = N3.frac (2870131948417651982035414582967666105273199175345885103208115815946149250420488550223451271021753495951900653655958943450221203474630878933733) (8192641687383620666347131958242895417905763183324992004620475547296925862832962512050897432795372458579139465190473893326114206055909538723047563741213995749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1175610297749 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (76098669973 : Int) * (76098669973 : Int) * (1382059572173492434467001 : Int) = (5791007571659571820729 : Int) * 1175610297749 * 1175610297749 := by decide +kernel
  have hBridge36 : (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) = N3.frac (5791007571659571820729) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G035082E2LogY ^ 2) = (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogY) := pow_two q11EdgeS005G035082E2LogY
  have hBridge38 : (q11EdgeS005G035082E2LogY ^ 2) = N3.frac (5791007571659571820729) (1382059572173492434467001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1382059572173492434467001 - (5791007571659571820729 : Int) * 1) * (1382059572173492434467001 : Int) = (1376268564601832862646272 : Int) * 1 * 1382059572173492434467001 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G035082E2LogY ^ 2)) = N3.frac (1376268564601832862646272) (1382059572173492434467001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8192641687383620666347131958242895417905763183324992004620475547296925862832962512050897432795372458579139465190473893326114206055909538723047563741213995749 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1382059572173492434467001 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8158313463768107288919032775822641854956235400258591523268841470617360661093683954233060407614332159882378023705653079470134742576385759416626885379099721728 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1376268564601832862646272 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2870131948417651982035414582967666105273199175345885103208115815946149250420488550223451271021753495951900653655958943450221203474630878933733 : Int) * 1382059572173492434467001 * (8158313463768107288919032775822641854956235400258591523268841470617360661093683954233060407614332159882378023705653079470134742576385759416626885379099721728 : Int) = (2870131948417651982035414582967666105273199175345885103208115815946149250420488550223451271021753495951900653655958943450221203474630878933733 : Int) * 8192641687383620666347131958242895417905763183324992004620475547296925862832962512050897432795372458579139465190473893326114206055909538723047563741213995749 * (1376268564601832862646272 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogP6) / ((1 : Rat) - (q11EdgeS005G035082E2LogY ^ 2))) = N3.frac (2870131948417651982035414582967666105273199175345885103208115815946149250420488550223451271021753495951900653655958943450221203474630878933733) (8158313463768107288919032775822641854956235400258591523268841470617360661093683954233060407614332159882378023705653079470134742576385759416626885379099721728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (8158313463768107288919032775822641854956235400258591523268841470617360661093683954233060407614332159882378023705653079470134742576385759416626885379099721728 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4079156731884053644459516387911320927478117700129295761634420735308680330546841977116530203807166079941189011852826539735067371288192879708313442689549860864 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2870131948417651982035414582967666105273199175345885103208115815946149250420488550223451271021753495951900653655958943450221203474630878933733 : Int) * (4079156731884053644459516387911320927478117700129295761634420735308680330546841977116530203807166079941189011852826539735067371288192879708313442689549860864 : Int) = (2870131948417651982035414582967666105273199175345885103208115815946149250420488550223451271021753495951900653655958943450221203474630878933733 : Int) * 1 * 8158313463768107288919032775822641854956235400258591523268841470617360661093683954233060407614332159882378023705653079470134742576385759416626885379099721728 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogP6) / ((1 : Rat) - (q11EdgeS005G035082E2LogY ^ 2)))) = N3.frac (2870131948417651982035414582967666105273199175345885103208115815946149250420488550223451271021753495951900653655958943450221203474630878933733) (4079156731884053644459516387911320927478117700129295761634420735308680330546841977116530203807166079941189011852826539735067371288192879708313442689549860864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G035082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G035082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G035082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G035082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1251708967723 : Int) * 549755813888 - (625854483861 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G035082E2LogUp - q11EdgeS005G035082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1251708967722 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (625854483861 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1251708967722 : Int) = (1 : Int) * 1099511627776 * (625854483861 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G035082E2LogUp - q11EdgeS005G035082E2LogDown) / q11EdgeS005G035082E2LogDown) = N3.frac (1) (1251708967722) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4079156731884053644459516387911320927478117700129295761634420735308680330546841977116530203807166079941189011852826539735067371288192879708313442689549860864 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2662881280335094266085587697001468864698454906369261157674608707672952417827696873296299673163957432361161046758753844407160728173967608 : Int) * 4079156731884053644459516387911320927478117700129295761634420735308680330546841977116530203807166079941189011852826539735067371288192879708313442689549860864 - (2870131948417651982035414582967666105273199175345885103208115815946149250420488550223451271021753495951900653655958943450221203474630878933733 : Int) * 20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285) * (4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920 : Int) = (610806632898641866367847143087140662842706769707227188891346746497500490607177816793459970135346783914064890263797688223473602104940038479230395057398246531281 : Int) * 20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285 * 4079156731884053644459516387911320927478117700129295761634420735308680330546841977116530203807166079941189011852826539735067371288192879708313442689549860864 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogP6) / ((1 : Rat) - (q11EdgeS005G035082E2LogY ^ 2))))) = N3.frac (610806632898641866367847143087140662842706769707227188891346746497500490607177816793459970135346783914064890263797688223473602104940038479230395057398246531281) (4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G035082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (449316599400146671233247893146283690570566744198735866993690104416039064577255485875090826549270326836783724659921136226082116493021276098547175055163392000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((610806632898641866367847143087140662842706769707227188891346746497500490607177816793459970135346783914064890263797688223473602104940038479230395057398246531281 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920) * (449316599400146671233247893146283690570566744198735866993690104416039064577255485875090826549270326836783724659921136226082116493021276098547175055163392000000000000000000000 : Int) = (681136127914589715443283856267154954400425797853559516731497532135035054156232558915243435847423566423361847944943870473484895784228991413371389489732208398177260947075415553 : Int) * 4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogP6) / ((1 : Rat) - (q11EdgeS005G035082E2LogY ^ 2))))) + ((q11EdgeS005G035082E2LogK : Rat) * L2.lo)) = N3.frac (681136127914589715443283856267154954400425797853559516731497532135035054156232558915243435847423566423361847944943870473484895784228991413371389489732208398177260947075415553) (449316599400146671233247893146283690570566744198735866993690104416039064577255485875090826549270326836783724659921136226082116493021276098547175055163392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4079156731884053644459516387911320927478117700129295761634420735308680330546841977116530203807166079941189011852826539735067371288192879708313442689549860864 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2662881280335094266085587697001468864698454906369261157674608707672952417827696873296299673163957432361161046758753844407160728173967608 : Int) * 4079156731884053644459516387911320927478117700129295761634420735308680330546841977116530203807166079941189011852826539735067371288192879708313442689549860864 + (2870131948417651982035414582967666105273199175345885103208115815946149250420488550223451271021753495951900653655958943450221203474630878933733 : Int) * 20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285) * (4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920 : Int) = (610806632898648496372647987863219164650393425015930369981441795492088901354712652398228441463897800086500950514373337113983547370099408490210421454728583454511 : Int) * 20539999880135927328707160437932085815331665966528691747562542239842497555882977262935583980042581590180211630484746558212274681947175285 * 4079156731884053644459516387911320927478117700129295761634420735308680330546841977116530203807166079941189011852826539735067371288192879708313442689549860864 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogP6) / ((1 : Rat) - (q11EdgeS005G035082E2LogY ^ 2))))) = N3.frac (610806632898648496372647987863219164650393425015930369981441795492088901354712652398228441463897800086500950514373337113983547370099408490210421454728583454511) (4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1251708967722 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((610806632898648496372647987863219164650393425015930369981441795492088901354712652398228441463897800086500950514373337113983547370099408490210421454728583454511 : Int) * 1251708967722 + (1 : Int) * 4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920) * (4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920 : Int) = (610806632902412491156435837587440173548183007797622743345471105858017272837794982646483473773121050268855911778042059618486622488792540436225650017871174573871 : Int) * 4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920 * 1251708967722 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogP6) / ((1 : Rat) - (q11EdgeS005G035082E2LogY ^ 2))))) + ((q11EdgeS005G035082E2LogUp - q11EdgeS005G035082E2LogDown) / q11EdgeS005G035082E2LogDown)) = N3.frac (610806632902412491156435837587440173548183007797622743345471105858017272837794982646483473773121050268855911778042059618486622488792540436225650017871174573871) (4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G035082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (449316599400146671233247893146283690570566744198735866993690104416039064577255485875090826549270326836783724659921136226082116493021276098547175055163392000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((610806632902412491156435837587440173548183007797622743345471105858017272837794982646483473773121050268855911778042059618486622488792540436225650017871174573871 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920) * (449316599400146671233247893146283690570566744198735866993690104416039064577255485875090826549270326836783724659921136226082116493021276098547175055163392000000000000000000000 : Int) = (681136127914949310245950667881282273223684934143773168941408765202339231959271411392468410975724945753227323245259624890873541624037696863790172733688645851896991710759961087 : Int) * 4711426025326081959350741428037575671237225943649336604687755949281525781781602483569592385397276822332073308690014653394002813837862776063102026306430089297920 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogP6) / ((1 : Rat) - (q11EdgeS005G035082E2LogY ^ 2))))) + ((q11EdgeS005G035082E2LogUp - q11EdgeS005G035082E2LogDown) / q11EdgeS005G035082E2LogDown)) + ((q11EdgeS005G035082E2LogK : Rat) * L2.hi)) = N3.frac (681136127914949310245950667881282273223684934143773168941408765202339231959271411392468410975724945753227323245259624890873541624037696863790172733688645851896991710759961087) (449316599400146671233247893146283690570566744198735866993690104416039064577255485875090826549270326836783724659921136226082116493021276098547175055163392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (449316599400146671233247893146283690570566744198735866993690104416039064577255485875090826549270326836783724659921136226082116493021276098547175055163392000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1666791509016 : Int) * 449316599400146671233247893146283690570566744198735866993690104416039064577255485875090826549270326836783724659921136226082116493021276098547175055163392000000000000000000000 ≤ (681136127914589715443283856267154954400425797853559516731497532135035054156232558915243435847423566423361847944943870473484895784228991413371389489732208398177260947075415553 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (681136127914589715443283856267154954400425797853559516731497532135035054156232558915243435847423566423361847944943870473484895784228991413371389489732208398177260947075415553 : Int) * 1099511627776 < ((1666791509016 : Int)+1) * 449316599400146671233247893146283690570566744198735866993690104416039064577255485875090826549270326836783724659921136226082116493021276098547175055163392000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogP6) / ((1 : Rat) - (q11EdgeS005G035082E2LogY ^ 2))))) + ((q11EdgeS005G035082E2LogK : Rat) * L2.lo))) = N3.frac (1666791509016) 1099511627776 := root129_rdn_cert (1666791509016 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (449316599400146671233247893146283690570566744198735866993690104416039064577255485875090826549270326836783724659921136226082116493021276098547175055163392000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1666791509018 : Int)-1) * 449316599400146671233247893146283690570566744198735866993690104416039064577255485875090826549270326836783724659921136226082116493021276098547175055163392000000000000000000000 < (681136127914949310245950667881282273223684934143773168941408765202339231959271411392468410975724945753227323245259624890873541624037696863790172733688645851896991710759961087 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (681136127914949310245950667881282273223684934143773168941408765202339231959271411392468410975724945753227323245259624890873541624037696863790172733688645851896991710759961087 : Int) * 1099511627776 ≤ (1666791509018 : Int) * 449316599400146671233247893146283690570566744198735866993690104416039064577255485875090826549270326836783724659921136226082116493021276098547175055163392000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogP6) / ((1 : Rat) - (q11EdgeS005G035082E2LogY ^ 2))))) + ((q11EdgeS005G035082E2LogUp - q11EdgeS005G035082E2LogDown) / q11EdgeS005G035082E2LogDown)) + ((q11EdgeS005G035082E2LogK : Rat) * L2.hi))) = N3.frac (1666791509018) 1099511627776 := root129_rup_cert (1666791509018 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G035082E2LogPositive.lo = N3.frac (208348938627) (137438953472) := by simp only [q11EdgeS005G035082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G035082E2LogPositive.hi = N3.frac (833395754509) (549755813888) := by simp only [q11EdgeS005G035082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1666791509016 : Int) * 137438953472 = (208348938627 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogP6) / ((1 : Rat) - (q11EdgeS005G035082E2LogY ^ 2))))) + ((q11EdgeS005G035082E2LogK : Rat) * L2.lo))) = q11EdgeS005G035082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1666791509018 : Int) * 549755813888 = (833395754509 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082E2LogY * q11EdgeS005G035082E2LogP6) / ((1 : Rat) - (q11EdgeS005G035082E2LogY ^ 2))))) + ((q11EdgeS005G035082E2LogUp - q11EdgeS005G035082E2LogDown) / q11EdgeS005G035082E2LogDown)) + ((q11EdgeS005G035082E2LogK : Rat) * L2.hi))) = q11EdgeS005G035082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G035082E2LogValue : QI := ⟨((208348938627 : Rat) / 137438953472), ((833395754509 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082E2LogValue_exact : logI q11EdgeS005G035082E2LogArgument = q11EdgeS005G035082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082E2LogArgument q11EdgeS005G035082E2LogK q11EdgeS005G035082E2LogPositive q11EdgeS005G035082E2LogValue q11EdgeS005G035082E2LogK_exact q11EdgeS005G035082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E2LogArgument = N3.frac (301291691878957039007379653359437589111361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 66164285611861082016257581382184025000000 < (301291691878957039007379653359437589111361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082E2LogPositive.lo = N3.frac (208348938627) (137438953472) := by simp only [q11EdgeS005G035082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082E2LogPositive.hi = N3.frac (833395754509) (549755813888) := by simp only [q11EdgeS005G035082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082E2LogValue.lo = N3.frac (208348938627) (137438953472) := by simp only [q11EdgeS005G035082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082E2LogValue.hi = N3.frac (833395754509) (549755813888) := by simp only [q11EdgeS005G035082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (208348938627 : Int) * 137438953472 = (208348938627 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082E2LogPositive.lo = q11EdgeS005G035082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (833395754509 : Int) * 549755813888 = (833395754509 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082E2LogPositive.hi = q11EdgeS005G035082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082E2AtanMagnitude : Rat := ((545094085404508459231 : Rat) / 64530070013750000000)
def q11EdgeS005G035082E2AtanReduced : Rat := ((64530070013750000000 : Rat) / 545094085404508459231)
def q11EdgeS005G035082E2AtanRatio : Rat := ((64530070013750000000 : Rat) / 545094085404508459231)
def q11EdgeS005G035082E2AtanDown : Rat := ((130163882201 : Rat) / 1099511627776)
def q11EdgeS005G035082E2AtanUp : Rat := ((65081941101 : Rat) / 549755813888)
def q11EdgeS005G035082E2AtanIndex : Nat := 0
theorem q11EdgeS005G035082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082E2AtanArgument = q11EdgeS005G035082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082E2AtanArgument = N3.frac (-545094085404508459231) (64530070013750000000) := by simp only [q11EdgeS005G035082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-545094085404508459231 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G035082E2AtanArgument) = N3.frac (545094085404508459231) (64530070013750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-545094085404508459231) (64530070013750000000))
  have hBridge8 : q11EdgeS005G035082E2AtanMagnitude = N3.frac (545094085404508459231) (64530070013750000000) := by simp only [q11EdgeS005G035082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (545094085404508459231 : Int) * 64530070013750000000 = (545094085404508459231 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G035082E2AtanArgument) = q11EdgeS005G035082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G035082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082E2AtanMagnitude = q11EdgeS005G035082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G035082E2AtanMagnitude = N3.frac (545094085404508459231) (64530070013750000000) := by simp only [q11EdgeS005G035082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 64530070013750000000 < (545094085404508459231 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (545094085404508459231 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (545094085404508459231 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 64530070013750000000 * (545094085404508459231 : Int) = (64530070013750000000 : Int) * 1 * (545094085404508459231 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082E2AtanMagnitude) = N3.frac (64530070013750000000) (545094085404508459231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082E2AtanReduced = N3.frac (64530070013750000000) (545094085404508459231) := by simp only [q11EdgeS005G035082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (545094085404508459231 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (545094085404508459231 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (64530070013750000000 : Int) * 545094085404508459231 = (64530070013750000000 : Int) * 545094085404508459231 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082E2AtanMagnitude) = q11EdgeS005G035082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082E2AtanIndex_exact : atIdx q11EdgeS005G035082E2AtanReduced = q11EdgeS005G035082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G035082E2AtanReduced = N3.frac (64530070013750000000) (545094085404508459231) := by simp only [q11EdgeS005G035082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (545094085404508459231 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (64530070013750000000 : Int) * 8 < (1 : Int) * 545094085404508459231 := by decide +kernel
  have hBridge13 : q11EdgeS005G035082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G035082E2AtanIndex]
theorem q11EdgeS005G035082E2AtanRatio_exact : (q11EdgeS005G035082E2AtanReduced - (q11EdgeS005G035082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082E2AtanReduced * ((q11EdgeS005G035082E2AtanIndex : Rat) / 4)) = q11EdgeS005G035082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G035082E2AtanReduced = N3.frac (64530070013750000000) (545094085404508459231) := by simp only [q11EdgeS005G035082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G035082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G035082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G035082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (545094085404508459231 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (545094085404508459231 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((64530070013750000000 : Int) * 1 - (0 : Int) * 545094085404508459231) * (545094085404508459231 : Int) = (64530070013750000000 : Int) * 545094085404508459231 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082E2AtanReduced - ((q11EdgeS005G035082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (64530070013750000000) (545094085404508459231) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (545094085404508459231 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64530070013750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 545094085404508459231 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082E2AtanReduced * ((q11EdgeS005G035082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082E2AtanReduced * ((q11EdgeS005G035082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (545094085404508459231 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (545094085404508459231 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (64530070013750000000 : Int) * 1 * (545094085404508459231 : Int) = (64530070013750000000 : Int) * 545094085404508459231 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082E2AtanReduced - ((q11EdgeS005G035082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082E2AtanReduced * ((q11EdgeS005G035082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (64530070013750000000) (545094085404508459231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082E2AtanRatio = N3.frac (64530070013750000000) (545094085404508459231) := by simp only [q11EdgeS005G035082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (545094085404508459231 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (545094085404508459231 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (64530070013750000000 : Int) * 545094085404508459231 = (64530070013750000000 : Int) * 545094085404508459231 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082E2AtanReduced - ((q11EdgeS005G035082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082E2AtanReduced * ((q11EdgeS005G035082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082E2AtanDown_exact : rdn q11EdgeS005G035082E2AtanRatio = q11EdgeS005G035082E2AtanDown := by
  have hBridge1 : q11EdgeS005G035082E2AtanRatio = N3.frac (64530070013750000000) (545094085404508459231) := by simp only [q11EdgeS005G035082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (545094085404508459231 : Nat) := by decide +kernel
  have hInt3 : (130163882201 : Int) * 545094085404508459231 ≤ (64530070013750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (64530070013750000000 : Int) * 1099511627776 < ((130163882201 : Int)+1) * 545094085404508459231 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082E2AtanRatio) = N3.frac (130163882201) 1099511627776 := root129_rdn_cert (130163882201 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (130163882201 : Int) * 1099511627776 = (130163882201 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082E2AtanRatio) = q11EdgeS005G035082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082E2AtanUp_exact : rup q11EdgeS005G035082E2AtanRatio = q11EdgeS005G035082E2AtanUp := by
  have hBridge1 : q11EdgeS005G035082E2AtanRatio = N3.frac (64530070013750000000) (545094085404508459231) := by simp only [q11EdgeS005G035082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (545094085404508459231 : Nat) := by decide +kernel
  have hInt3 : ((130163882202 : Int)-1) * 545094085404508459231 < (64530070013750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (64530070013750000000 : Int) * 1099511627776 ≤ (130163882202 : Int) * 545094085404508459231 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082E2AtanRatio) = N3.frac (130163882202) 1099511627776 := root129_rup_cert (130163882202 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082E2AtanUp = N3.frac (65081941101) (549755813888) := by simp only [q11EdgeS005G035082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (130163882202 : Int) * 549755813888 = (65081941101 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082E2AtanRatio) = q11EdgeS005G035082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082E2AtanH0 : Rat := ((8906045236545236340732381971713066658831673709928168053741841873851641346594068540268196648151726042520040893450914387680053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G035082E2AtanH1 : Rat := ((2446525467707154787678079954547346785622628287207054812093920385128689364446736550344595580546724987 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G035082E2AtanH2 : Rat := ((1212300051958199399124897623046110984567310708548576817449386377524428411093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G035082E2AtanH3 : Rat := ((143129602369814641143511773602771430827474117584735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G035082E2AtanH4 : Rat := ((13145700289694198680328327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G035082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082E2AtanP1 : Rat := ((16942636229635804604401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G035082E2AtanP2 : Rat := ((287052922409767752691583038382635512108568801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G035082E2AtanP3 : Rat := ((4863433243042566680003220383081896748633919119805654060882095893201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G035082E2AtanP4 : Rat := ((82399380263988145670894163092657714020513749372924983014080233581781577527509408550577601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G035082E2AtanP5 : Rat := ((1396062725360183046241853508343133693565344711888858584532399213240991917307691460628046272776812107403856622001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G035082E2AtanP6 : Rat := ((23652982909531537462145422638517879439631893565523710429541978988365981065415557988251319148756014069494803895949517256922069998026401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G035082E2AtanH6_exact : hsum (-q11EdgeS005G035082E2AtanDown ^ 2) 6 0 = q11EdgeS005G035082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge8 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (-16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082E2AtanH5_exact : hsum (-q11EdgeS005G035082E2AtanDown ^ 2) 5 1 = q11EdgeS005G035082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge8 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (-16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-16942636229635804604401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH6)) = q11EdgeS005G035082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082E2AtanDown ^ 2) 5 0 q11EdgeS005G035082E2AtanH6 q11EdgeS005G035082E2AtanH5 q11EdgeS005G035082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0792f9b52ca1e794 : q11EdgeS005G035082E2AtanH4 = N3.frac (13145700289694198680328327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanH4_exact : hsum (-q11EdgeS005G035082E2AtanDown ^ 2) 4 2 = q11EdgeS005G035082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge8 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (-16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E2AtanH4 = N3.frac (13145700289694198680328327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0792f9b52ca1e794
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16942636229635804604401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16942636229635804604401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH5) = N3.frac (-16942636229635804604401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16942636229635804604401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13145700289694198680328327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH5)) = N3.frac (13145700289694198680328327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13145700289694198680328327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13145700289694198680328327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH5)) = q11EdgeS005G035082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082E2AtanDown ^ 2) 4 1 q11EdgeS005G035082E2AtanH5 q11EdgeS005G035082E2AtanH4 q11EdgeS005G035082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d416c8b438f68a56 : q11EdgeS005G035082E2AtanH3 = N3.frac (143129602369814641143511773602771430827474117584735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanH3_exact : hsum (-q11EdgeS005G035082E2AtanDown ^ 2) 3 3 = q11EdgeS005G035082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge8 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (-16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E2AtanH3 = N3.frac (143129602369814641143511773602771430827474117584735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d416c8b438f68a56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082E2AtanH4 = N3.frac (13145700289694198680328327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0792f9b52ca1e794
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16942636229635804604401 : Int) * (13145700289694198680328327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-222722817992106822664717833734369731209029167127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH4) = N3.frac (-222722817992106822664717833734369731209029167127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-222722817992106822664717833734369731209029167127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143129602369814641143511773602771430827474117584735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH4)) = N3.frac (143129602369814641143511773602771430827474117584735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143129602369814641143511773602771430827474117584735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143129602369814641143511773602771430827474117584735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH4)) = q11EdgeS005G035082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082E2AtanDown ^ 2) 3 2 q11EdgeS005G035082E2AtanH4 q11EdgeS005G035082E2AtanH3 q11EdgeS005G035082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_19158ba2ff75ece1 : q11EdgeS005G035082E2AtanH2 = N3.frac (1212300051958199399124897623046110984567310708548576817449386377524428411093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanH2_exact : hsum (-q11EdgeS005G035082E2AtanDown ^ 2) 2 4 = q11EdgeS005G035082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge8 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (-16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E2AtanH2 = N3.frac (1212300051958199399124897623046110984567310708548576817449386377524428411093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19158ba2ff75ece1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082E2AtanH3 = N3.frac (143129602369814641143511773602771430827474117584735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d416c8b438f68a56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16942636229635804604401 : Int) * (143129602369814641143511773602771430827474117584735 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2424992786644188255265508993746309380227126397245424105777343994271418735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH3) = N3.frac (-2424992786644188255265508993746309380227126397245424105777343994271418735) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2424992786644188255265508993746309380227126397245424105777343994271418735 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212300051958199399124897623046110984567310708548576817449386377524428411093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH3)) = N3.frac (1212300051958199399124897623046110984567310708548576817449386377524428411093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212300051958199399124897623046110984567310708548576817449386377524428411093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212300051958199399124897623046110984567310708548576817449386377524428411093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH3)) = q11EdgeS005G035082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082E2AtanDown ^ 2) 2 3 q11EdgeS005G035082E2AtanH3 q11EdgeS005G035082E2AtanH2 q11EdgeS005G035082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4ac8459179ed8021 : q11EdgeS005G035082E2AtanH1 = N3.frac (2446525467707154787678079954547346785622628287207054812093920385128689364446736550344595580546724987) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanH1_exact : hsum (-q11EdgeS005G035082E2AtanDown ^ 2) 1 5 = q11EdgeS005G035082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge8 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (-16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E2AtanH1 = N3.frac (2446525467707154787678079954547346785622628287207054812093920385128689364446736550344595580546724987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ac8459179ed8021
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082E2AtanH2 = N3.frac (1212300051958199399124897623046110984567310708548576817449386377524428411093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19158ba2ff75ece1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16942636229635804604401 : Int) * (1212300051958199399124897623046110984567310708548576817449386377524428411093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20539558781496357488170116078485906743495436114879137194912671905974418829903284931925629865020293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH2) = N3.frac (-20539558781496357488170116078485906743495436114879137194912671905974418829903284931925629865020293) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20539558781496357488170116078485906743495436114879137194912671905974418829903284931925629865020293 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446525467707154787678079954547346785622628287207054812093920385128689364446736550344595580546724987 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH2)) = N3.frac (2446525467707154787678079954547346785622628287207054812093920385128689364446736550344595580546724987) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446525467707154787678079954547346785622628287207054812093920385128689364446736550344595580546724987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446525467707154787678079954547346785622628287207054812093920385128689364446736550344595580546724987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH2)) = q11EdgeS005G035082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082E2AtanDown ^ 2) 1 4 q11EdgeS005G035082E2AtanH2 q11EdgeS005G035082E2AtanH1 q11EdgeS005G035082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bf37477e76777355 : q11EdgeS005G035082E2AtanH0 = N3.frac (8906045236545236340732381971713066658831673709928168053741841873851641346594068540268196648151726042520040893450914387680053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanH0_exact : hsum (-q11EdgeS005G035082E2AtanDown ^ 2) 0 6 = q11EdgeS005G035082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge8 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (-16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082E2AtanH0 = N3.frac (8906045236545236340732381971713066658831673709928168053741841873851641346594068540268196648151726042520040893450914387680053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf37477e76777355
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082E2AtanH1 = N3.frac (2446525467707154787678079954547346785622628287207054812093920385128689364446736550344595580546724987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ac8459179ed8021
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16942636229635804604401 : Int) * (2446525467707154787678079954547346785622628287207054812093920385128689364446736550344595580546724987 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-41450591025901922425377959277369485720756862225091418216392796561702663694286199123524500963951543405363597434655676867787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH1) = N3.frac (-41450591025901922425377959277369485720756862225091418216392796561702663694286199123524500963951543405363597434655676867787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-41450591025901922425377959277369485720756862225091418216392796561702663694286199123524500963951543405363597434655676867787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8906045236545236340732381971713066658831673709928168053741841873851641346594068540268196648151726042520040893450914387680053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH1)) = N3.frac (8906045236545236340732381971713066658831673709928168053741841873851641346594068540268196648151726042520040893450914387680053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8906045236545236340732381971713066658831673709928168053741841873851641346594068540268196648151726042520040893450914387680053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8906045236545236340732381971713066658831673709928168053741841873851641346594068540268196648151726042520040893450914387680053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082E2AtanDown ^ 2)) * q11EdgeS005G035082E2AtanH1)) = q11EdgeS005G035082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082E2AtanDown ^ 2) 0 5 q11EdgeS005G035082E2AtanH1 q11EdgeS005G035082E2AtanH0 q11EdgeS005G035082E2AtanH1_exact hBridge33
theorem q11EdgeS005G035082E2AtanP0_exact : (q11EdgeS005G035082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G035082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ff2b025cd5ca459f : q11EdgeS005G035082E2AtanP1 = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanP1_exact : (q11EdgeS005G035082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G035082E2AtanP1 = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff2b025cd5ca459f
  have hBridge2 : q11EdgeS005G035082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge10 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16942636229635804604401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082E2AtanP0 * (q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16942636229635804604401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16942636229635804604401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082E2AtanP0 * (q11EdgeS005G035082E2AtanDown ^ 2)) = q11EdgeS005G035082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E2AtanDown ^ 2) 0 q11EdgeS005G035082E2AtanP0 q11EdgeS005G035082E2AtanP1 q11EdgeS005G035082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6a2bbde5ef23bbd6 : q11EdgeS005G035082E2AtanP2 = N3.frac (287052922409767752691583038382635512108568801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanP2_exact : (q11EdgeS005G035082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G035082E2AtanP2 = N3.frac (287052922409767752691583038382635512108568801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a2bbde5ef23bbd6
  have hBridge2 : q11EdgeS005G035082E2AtanP1 = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff2b025cd5ca459f
  have hBridge3 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge10 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16942636229635804604401 : Int) * (16942636229635804604401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (287052922409767752691583038382635512108568801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082E2AtanP1 * (q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (287052922409767752691583038382635512108568801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (287052922409767752691583038382635512108568801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (287052922409767752691583038382635512108568801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082E2AtanP1 * (q11EdgeS005G035082E2AtanDown ^ 2)) = q11EdgeS005G035082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E2AtanDown ^ 2) 1 q11EdgeS005G035082E2AtanP1 q11EdgeS005G035082E2AtanP2 q11EdgeS005G035082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_29fd5391ea258e8a : q11EdgeS005G035082E2AtanP3 = N3.frac (4863433243042566680003220383081896748633919119805654060882095893201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanP3_exact : (q11EdgeS005G035082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G035082E2AtanP3 = N3.frac (4863433243042566680003220383081896748633919119805654060882095893201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29fd5391ea258e8a
  have hBridge2 : q11EdgeS005G035082E2AtanP2 = N3.frac (287052922409767752691583038382635512108568801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a2bbde5ef23bbd6
  have hBridge3 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge10 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (287052922409767752691583038382635512108568801 : Int) * (16942636229635804604401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4863433243042566680003220383081896748633919119805654060882095893201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082E2AtanP2 * (q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (4863433243042566680003220383081896748633919119805654060882095893201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4863433243042566680003220383081896748633919119805654060882095893201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4863433243042566680003220383081896748633919119805654060882095893201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082E2AtanP2 * (q11EdgeS005G035082E2AtanDown ^ 2)) = q11EdgeS005G035082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E2AtanDown ^ 2) 2 q11EdgeS005G035082E2AtanP2 q11EdgeS005G035082E2AtanP3 q11EdgeS005G035082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_57888d946c467fea : q11EdgeS005G035082E2AtanP4 = N3.frac (82399380263988145670894163092657714020513749372924983014080233581781577527509408550577601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanP4_exact : (q11EdgeS005G035082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G035082E2AtanP4 = N3.frac (82399380263988145670894163092657714020513749372924983014080233581781577527509408550577601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57888d946c467fea
  have hBridge2 : q11EdgeS005G035082E2AtanP3 = N3.frac (4863433243042566680003220383081896748633919119805654060882095893201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29fd5391ea258e8a
  have hBridge3 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge10 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4863433243042566680003220383081896748633919119805654060882095893201 : Int) * (16942636229635804604401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (82399380263988145670894163092657714020513749372924983014080233581781577527509408550577601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082E2AtanP3 * (q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (82399380263988145670894163092657714020513749372924983014080233581781577527509408550577601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82399380263988145670894163092657714020513749372924983014080233581781577527509408550577601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (82399380263988145670894163092657714020513749372924983014080233581781577527509408550577601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082E2AtanP3 * (q11EdgeS005G035082E2AtanDown ^ 2)) = q11EdgeS005G035082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E2AtanDown ^ 2) 3 q11EdgeS005G035082E2AtanP3 q11EdgeS005G035082E2AtanP4 q11EdgeS005G035082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c4b719665f0c0a3c : q11EdgeS005G035082E2AtanP5 = N3.frac (1396062725360183046241853508343133693565344711888858584532399213240991917307691460628046272776812107403856622001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanP5_exact : (q11EdgeS005G035082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G035082E2AtanP5 = N3.frac (1396062725360183046241853508343133693565344711888858584532399213240991917307691460628046272776812107403856622001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4b719665f0c0a3c
  have hBridge2 : q11EdgeS005G035082E2AtanP4 = N3.frac (82399380263988145670894163092657714020513749372924983014080233581781577527509408550577601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57888d946c467fea
  have hBridge3 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge10 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82399380263988145670894163092657714020513749372924983014080233581781577527509408550577601 : Int) * (16942636229635804604401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1396062725360183046241853508343133693565344711888858584532399213240991917307691460628046272776812107403856622001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082E2AtanP4 * (q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (1396062725360183046241853508343133693565344711888858584532399213240991917307691460628046272776812107403856622001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1396062725360183046241853508343133693565344711888858584532399213240991917307691460628046272776812107403856622001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1396062725360183046241853508343133693565344711888858584532399213240991917307691460628046272776812107403856622001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082E2AtanP4 * (q11EdgeS005G035082E2AtanDown ^ 2)) = q11EdgeS005G035082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E2AtanDown ^ 2) 4 q11EdgeS005G035082E2AtanP4 q11EdgeS005G035082E2AtanP5 q11EdgeS005G035082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c600dfbc6d494197 : q11EdgeS005G035082E2AtanP6 = N3.frac (23652982909531537462145422638517879439631893565523710429541978988365981065415557988251319148756014069494803895949517256922069998026401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanP6_exact : (q11EdgeS005G035082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G035082E2AtanP6 = N3.frac (23652982909531537462145422638517879439631893565523710429541978988365981065415557988251319148756014069494803895949517256922069998026401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c600dfbc6d494197
  have hBridge2 : q11EdgeS005G035082E2AtanP5 = N3.frac (1396062725360183046241853508343133693565344711888858584532399213240991917307691460628046272776812107403856622001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4b719665f0c0a3c
  have hBridge3 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130163882201 : Int) * (130163882201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16942636229635804604401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082E2AtanDown ^ 2) = (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanDown) := pow_two q11EdgeS005G035082E2AtanDown
  have hBridge10 : (q11EdgeS005G035082E2AtanDown ^ 2) = N3.frac (16942636229635804604401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1396062725360183046241853508343133693565344711888858584532399213240991917307691460628046272776812107403856622001 : Int) * (16942636229635804604401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (23652982909531537462145422638517879439631893565523710429541978988365981065415557988251319148756014069494803895949517256922069998026401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082E2AtanP5 * (q11EdgeS005G035082E2AtanDown ^ 2)) = N3.frac (23652982909531537462145422638517879439631893565523710429541978988365981065415557988251319148756014069494803895949517256922069998026401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23652982909531537462145422638517879439631893565523710429541978988365981065415557988251319148756014069494803895949517256922069998026401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (23652982909531537462145422638517879439631893565523710429541978988365981065415557988251319148756014069494803895949517256922069998026401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082E2AtanP5 * (q11EdgeS005G035082E2AtanDown ^ 2)) = q11EdgeS005G035082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082E2AtanDown ^ 2) 5 q11EdgeS005G035082E2AtanP5 q11EdgeS005G035082E2AtanP6 q11EdgeS005G035082E2AtanP5_exact hBridge19
def q11EdgeS005G035082E2AtanSeries : QI := ⟨((18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599 : Rat) / (45045 * 2 ^ 520)), ((18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G035082E2AtanShifted : QI := ⟨((18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599 : Rat) / (45045 * 2 ^ 520)), ((18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G035082E2AtanPositive : QI := ⟨((4284779661578911783690613855330637887009584144404093100833883360737141649938484795950536642264020672293943621185021129050234119815314536328776925843147268236647404326067874307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4284779661582000830155616600090969993460572125838739022106394177639188929923861185781415261190122338844931650091143991975539862959426918102146257605225481213755281919316874749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G035082E2AtanValue : QI := ⟨((-399386986829 : Rat) / 274877906944), ((-798773973657 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_476f9538e2ecae47 : q11EdgeS005G035082E2AtanSeries.lo = N3.frac (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6adffe846d5cd6f5 : q11EdgeS005G035082E2AtanSeries.hi = N3.frac (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanSeries_exact : atser q11EdgeS005G035082E2AtanRatio = q11EdgeS005G035082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082E2AtanRatio q11EdgeS005G035082E2AtanDown q11EdgeS005G035082E2AtanUp q11EdgeS005G035082E2AtanH0 q11EdgeS005G035082E2AtanP6 q11EdgeS005G035082E2AtanSeries
    q11EdgeS005G035082E2AtanDown_exact q11EdgeS005G035082E2AtanUp_exact q11EdgeS005G035082E2AtanH0_exact q11EdgeS005G035082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E2AtanDown = N3.frac (130163882201) (1099511627776) := by simp only [q11EdgeS005G035082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082E2AtanUp = N3.frac (65081941101) (549755813888) := by simp only [q11EdgeS005G035082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082E2AtanH0 = N3.frac (8906045236545236340732381971713066658831673709928168053741841873851641346594068540268196648151726042520040893450914387680053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf37477e76777355
  have hBridge7 : q11EdgeS005G035082E2AtanP6 = N3.frac (23652982909531537462145422638517879439631893565523710429541978988365981065415557988251319148756014069494803895949517256922069998026401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c600dfbc6d494197
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (130163882201 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G035082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (130163882201 : Int) * (8906045236545236340732381971713066658831673709928168053741841873851641346594068540268196648151726042520040893450914387680053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1159245423046451323262794065032195722752626633066758710718984542932794146388571350040789573456724312973402520036847612733722464369436653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanH0) = N3.frac (1159245423046451323262794065032195722752626633066758710718984542932794146388571350040789573456724312973402520036847612733722464369436653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (130163882201 : Int) * (23652982909531537462145422638517879439631893565523710429541978988365981065415557988251319148756014069494803895949517256922069998026401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3078764081138529282317115289051399864612565684865398119223337263426086708874547165095429247661533411032020281893968825272820971060184762251988601 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanP6) = N3.frac (3078764081138529282317115289051399864612565684865398119223337263426086708874547165095429247661533411032020281893968825272820971060184762251988601) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3078764081138529282317115289051399864612565684865398119223337263426086708874547165095429247661533411032020281893968825272820971060184762251988601 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3078764081138529282317115289051399864612565684865398119223337263426086708874547165095429247661533411032020281893968825272820971060184762251988601 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanP6) / (13 : Rat)) = N3.frac (3078764081138529282317115289051399864612565684865398119223337263426086708874547165095429247661533411032020281893968825272820971060184762251988601) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1159245423046451323262794065032195722752626633066758710718984542932794146388571350040789573456724312973402520036847612733722464369436653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3078764081138529282317115289051399864612565684865398119223337263426086708874547165095429247661533411032020281893968825272820971060184762251988601 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanH0) - ((q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanP6) / (13 : Rat))) = N3.frac (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1159245423046451323262794065032195722752626633066758710718984542932794146388571350040789573456724312973402520036847612733722464369436653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3078764081138529282317115289051399864612565684865398119223337263426086708874547165095429247661533411032020281893968825272820971060184762251988601 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18218742401492871000225915950904348826068251056639076255301544840824759189122620660950584049863364582747730072749117888381726715997552200397339217605660098798529 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanH0) + ((q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanP6) / (13 : Rat))) = N3.frac (18218742401492871000225915950904348826068251056639076255301544840824759189122620660950584049863364582747730072749117888381726715997552200397339217605660098798529) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((65081941101 : Int) * 1099511627776 - (130163882201 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082E2AtanUp - q11EdgeS005G035082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18218742401492871000225915950904348826068251056639076255301544840824759189122620660950584049863364582747730072749117888381726715997552200397339217605660098798529 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanH0) + ((q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G035082E2AtanUp - q11EdgeS005G035082E2AtanDown)) = N3.frac (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G035082E2AtanSeries.lo = N3.frac (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_476f9538e2ecae47
  have hBridge52 : q11EdgeS005G035082E2AtanSeries.hi = N3.frac (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6adffe846d5cd6f5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanH0) - ((q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanP6) / (13 : Rat))) = q11EdgeS005G035082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanH0) + ((q11EdgeS005G035082E2AtanDown * q11EdgeS005G035082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G035082E2AtanUp - q11EdgeS005G035082E2AtanDown)) = q11EdgeS005G035082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a32b5af44eec1851 : q11EdgeS005G035082E2AtanShifted.lo = N3.frac (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4a9d9ded978aa0e : q11EdgeS005G035082E2AtanShifted.hi = N3.frac (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanShifted_exact : atanS q11EdgeS005G035082E2AtanReduced = q11EdgeS005G035082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082E2AtanReduced q11EdgeS005G035082E2AtanRatio q11EdgeS005G035082E2AtanIndex q11EdgeS005G035082E2AtanSeries q11EdgeS005G035082E2AtanShifted
    q11EdgeS005G035082E2AtanIndex_exact q11EdgeS005G035082E2AtanRatio_exact q11EdgeS005G035082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E2AtanSeries.lo = N3.frac (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_476f9538e2ecae47
  have hBridge5 : q11EdgeS005G035082E2AtanSeries.hi = N3.frac (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6adffe846d5cd6f5
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G035082E2AtanSeries.lo) = N3.frac (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G035082E2AtanSeries.hi) = N3.frac (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G035082E2AtanShifted.lo = N3.frac (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a32b5af44eec1851
  have hBridge17 : q11EdgeS005G035082E2AtanShifted.hi = N3.frac (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4a9d9ded978aa0e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G035082E2AtanSeries.lo) = q11EdgeS005G035082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G035082E2AtanSeries.hi) = q11EdgeS005G035082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G035082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_56dfb236284bddde : q11EdgeS005G035082E2AtanPositive.lo = N3.frac (4284779661578911783690613855330637887009584144404093100833883360737141649938484795950536642264020672293943621185021129050234119815314536328776925843147268236647404326067874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5687e52f5983a37 : q11EdgeS005G035082E2AtanPositive.hi = N3.frac (4284779661582000830155616600090969993460572125838739022106394177639188929923861185781415261190122338844931650091143991975539862959426918102146257605225481213755281919316874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082E2AtanPositive_exact : atanP q11EdgeS005G035082E2AtanMagnitude = q11EdgeS005G035082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082E2AtanMagnitude q11EdgeS005G035082E2AtanReduced q11EdgeS005G035082E2AtanShifted q11EdgeS005G035082E2AtanPositive
    q11EdgeS005G035082E2AtanReduced_exact q11EdgeS005G035082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E2AtanMagnitude = N3.frac (545094085404508459231) (64530070013750000000) := by simp only [q11EdgeS005G035082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 64530070013750000000 < (545094085404508459231 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082E2AtanShifted.lo = N3.frac (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a32b5af44eec1851
  have hBridge24 : q11EdgeS005G035082E2AtanShifted.hi = N3.frac (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4a9d9ded978aa0e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18218742401633490163674899820966932873284284232881521858637888466315209914368945530925720392221683771160225068590012292494090477325877654461812758417281939776449 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4284779661578911783690613855330637887009584144404093100833883360737141649938484795950536642264020672293943621185021129050234119815314536328776925843147268236647404326067874307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082E2AtanShifted.hi) = N3.frac (4284779661578911783690613855330637887009584144404093100833883360737141649938484795950536642264020672293943621185021129050234119815314536328776925843147268236647404326067874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18218742401471535165143625942977891217115124855577311175105427631858541461887077880058083438009253258061435646210665987828201512038411551067892137203253817793599 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4284779661582000830155616600090969993460572125838739022106394177639188929923861185781415261190122338844931650091143991975539862959426918102146257605225481213755281919316874749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082E2AtanShifted.lo) = N3.frac (4284779661582000830155616600090969993460572125838739022106394177639188929923861185781415261190122338844931650091143991975539862959426918102146257605225481213755281919316874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082E2AtanPositive.lo = N3.frac (4284779661578911783690613855330637887009584144404093100833883360737141649938484795950536642264020672293943621185021129050234119815314536328776925843147268236647404326067874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56dfb236284bddde
  have hBridge46 : q11EdgeS005G035082E2AtanPositive.hi = N3.frac (4284779661582000830155616600090969993460572125838739022106394177639188929923861185781415261190122338844931650091143991975539862959426918102146257605225481213755281919316874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5687e52f5983a37
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4284779661578911783690613855330637887009584144404093100833883360737141649938484795950536642264020672293943621185021129050234119815314536328776925843147268236647404326067874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4284779661578911783690613855330637887009584144404093100833883360737141649938484795950536642264020672293943621185021129050234119815314536328776925843147268236647404326067874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082E2AtanShifted.hi) = q11EdgeS005G035082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4284779661582000830155616600090969993460572125838739022106394177639188929923861185781415261190122338844931650091143991975539862959426918102146257605225481213755281919316874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4284779661582000830155616600090969993460572125838739022106394177639188929923861185781415261190122338844931650091143991975539862959426918102146257605225481213755281919316874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082E2AtanShifted.lo) = q11EdgeS005G035082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082E2AtanValue_exact : atanI q11EdgeS005G035082E2AtanArgument = q11EdgeS005G035082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082E2AtanArgument q11EdgeS005G035082E2AtanMagnitude q11EdgeS005G035082E2AtanPositive q11EdgeS005G035082E2AtanValue
    q11EdgeS005G035082E2AtanMagnitude_exact q11EdgeS005G035082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E2AtanArgument = N3.frac (-545094085404508459231) (64530070013750000000) := by simp only [q11EdgeS005G035082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-545094085404508459231 : Int) * 1 < (0 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G035082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082E2AtanPositive.lo = N3.frac (4284779661578911783690613855330637887009584144404093100833883360737141649938484795950536642264020672293943621185021129050234119815314536328776925843147268236647404326067874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56dfb236284bddde
  have hBridge10 : q11EdgeS005G035082E2AtanPositive.hi = N3.frac (4284779661582000830155616600090969993460572125838739022106394177639188929923861185781415261190122338844931650091143991975539862959426918102146257605225481213755281919316874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5687e52f5983a37
  have hBridge11 : (-q11EdgeS005G035082E2AtanPositive.hi) = N3.frac (-4284779661582000830155616600090969993460572125838739022106394177639188929923861185781415261190122338844931650091143991975539862959426918102146257605225481213755281919316874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4284779661582000830155616600090969993460572125838739022106394177639188929923861185781415261190122338844931650091143991975539862959426918102146257605225481213755281919316874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-1597547947316 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-4284779661582000830155616600090969993460572125838739022106394177639188929923861185781415261190122338844931650091143991975539862959426918102146257605225481213755281919316874749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1402394491738232861008383540020907932979604506632064939857772438461462183534973334202555310479195461001324533573721546631985024351998687339596895810739509574121546781898571776 rfl
  have hInt14 : (-4284779661582000830155616600090969993460572125838739022106394177639188929923861185781415261190122338844931650091143991975539862959426918102146257605225481213755281919316874749 : Int) * 1099511627776 < ((-1597547947316 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1546603106915401349686499057851076143252368312648132128987724755056344753645997972291782715697211594175909280156797321340218802070189463262146774694529328825878453218101428223 rfl
  have hBridge15 : (rdn (-q11EdgeS005G035082E2AtanPositive.hi)) = N3.frac (-1597547947316) 1099511627776 := root129_rdn_cert (-1597547947316 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G035082E2AtanPositive.lo) = N3.frac (-4284779661578911783690613855330637887009584144404093100833883360737141649938484795950536642264020672293943621185021129050234119815314536328776925843147268236647404326067874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (4284779661578911783690613855330637887009584144404093100833883360737141649938484795950536642264020672293943621185021129050234119815314536328776925843147268236647404326067874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1597547947314 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (-4284779661578911783690613855330637887009584144404093100833883360737141649938484795950536642264020672293943621185021129050234119815314536328776925843147268236647404326067874307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1849839400095465158054110300429629687367636347889381445549773608578075105341685671421061727846007769484980427895441425524138232243478030497847524390560188479887251250262048767 rfl
  have hInt19 : (-4284779661578911783690613855330637887009584144404093100833883360737141649938484795950536642264020672293943621185021129050234119815314536328776925843147268236647404326067874307 : Int) * 1099511627776 ≤ (-1597547947314 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1099158198558169052640772297442354388864336471390815623295723584939731831839285635073276298330399285692253385835077442448065594178710120103896146114708649920112748749737951232 rfl
  have hBridge20 : (rup (-q11EdgeS005G035082E2AtanPositive.lo)) = N3.frac (-1597547947314) 1099511627776 := root129_rup_cert (-1597547947314 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082E2AtanValue.lo = N3.frac (-399386986829) (274877906944) := by simp only [q11EdgeS005G035082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G035082E2AtanValue.hi = N3.frac (-798773973657) (549755813888) := by simp only [q11EdgeS005G035082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1597547947316 : Int) * 274877906944 = (-399386986829 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G035082E2AtanPositive.hi)) = q11EdgeS005G035082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1597547947314 : Int) * 549755813888 = (-798773973657 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G035082E2AtanPositive.lo)) = q11EdgeS005G035082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G035082E2 : EV := ⟨⟨((163158477137 : Rat) / 1099511627776), ((40789619285 : Rat) / 274877906944)⟩, ⟨((208348938627 : Rat) / 274877906944), ((833395754509 : Rat) / 1099511627776)⟩, ⟨((-399386986829 : Rat) / 274877906944), ((-798773973657 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G035082E2AtU_exact : edge q11EdgeS005G035082E2U q11EdgeS005G035082Y = q11EdgeS005G035082E2 := by
  refine q11Edge082_exact q11EdgeS005G035082E2U q11EdgeS005G035082Y q11EdgeS005G035082E2LogArgument q11EdgeS005G035082E2AtanArgument q11EdgeS005G035082E2LogValue q11EdgeS005G035082E2AtanValue q11EdgeS005G035082E2
    q11EdgeS005G035082E2LogArgument_exact q11EdgeS005G035082E2AtanArgument_exact q11EdgeS005G035082E2LogValue_exact q11EdgeS005G035082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082E2U = N3.frac (-545094085404508459231) (257224193286442405000) := by simp only [q11EdgeS005G035082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-545094085404508459231 : Int) * 1 < (0 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G035082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082E2LogValue.lo = N3.frac (208348938627) (137438953472) := by simp only [q11EdgeS005G035082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082E2LogValue.hi = N3.frac (833395754509) (549755813888) := by simp only [q11EdgeS005G035082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (208348938627 : Int) * (274877906944 : Int) = (208348938627 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.lo) = N3.frac (208348938627) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (833395754509 : Int) * (1099511627776 : Int) = (833395754509 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.hi) = N3.frac (833395754509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082E2AtanValue.lo = N3.frac (-399386986829) (274877906944) := by simp only [q11EdgeS005G035082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082E2AtanValue.hi = N3.frac (-798773973657) (549755813888) := by simp only [q11EdgeS005G035082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((833395754509 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-266115873267 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.hi) - (1 : Rat)) = N3.frac (-266115873267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-545094085404508459231 : Int) * (-266115873267 : Int) * (282820991463744739753622241280000 : Int) = (145058188550097447567146232277677 : Int) * 257224193286442405000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.hi) - (1 : Rat))) = N3.frac (145058188550097447567146232277677) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (883815598324202311730069504 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (-399386986829 : Int) * (883815598324202311730069504 : Int) = (-322155877783200238736234375 : Int) * 51444838657288481 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082E2AtanValue.lo) = N3.frac (-322155877783200238736234375) (883815598324202311730069504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (883815598324202311730069504 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((145058188550097447567146232277677 : Int) * 883815598324202311730069504 + (-322155877783200238736234375 : Int) * 282820991463744739753622241280000) * (282820991463744739753622241280000 : Int) = (41968307659473371171551232277677 : Int) * 282820991463744739753622241280000 * 883815598324202311730069504 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082E2AtanValue.lo)) = N3.frac (41968307659473371171551232277677) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((208348938627 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-66528968317 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.lo) - (1 : Rat)) = N3.frac (-66528968317) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (70705247865936184938405560320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-545094085404508459231 : Int) * (-66528968317 : Int) * (70705247865936184938405560320000 : Int) = (36264547137660635413137685184227 : Int) * 257224193286442405000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.lo) - (1 : Rat))) = N3.frac (36264547137660635413137685184227) (70705247865936184938405560320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (-798773973657 : Int) * (1767631196648404623460139008 : Int) = (-644311755565593851597296875 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082E2AtanValue.hi) = N3.frac (-644311755565593851597296875) (1767631196648404623460139008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (70705247865936184938405560320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (70705247865936184938405560320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((36264547137660635413137685184227 : Int) * 1767631196648404623460139008 + (-644311755565593851597296875 : Int) * 70705247865936184938405560320000) * (70705247865936184938405560320000 : Int) = (10492076915036881349245810184227 : Int) * 70705247865936184938405560320000 * 1767631196648404623460139008 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082E2AtanValue.hi)) = N3.frac (10492076915036881349245810184227) (70705247865936184938405560320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (282820991463744739753622241280000 : Nat) := by decide +kernel
  have hInt79 : (163158477137 : Int) * 282820991463744739753622241280000 ≤ (41968307659473371171551232277677 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (41968307659473371171551232277677 : Int) * 1099511627776 < ((163158477137 : Int)+1) * 282820991463744739753622241280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082E2AtanValue.lo))) = N3.frac (163158477137) 1099511627776 := root129_rdn_cert (163158477137 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70705247865936184938405560320000 : Nat) := by decide +kernel
  have hInt83 : ((163158477140 : Int)-1) * 70705247865936184938405560320000 < (10492076915036881349245810184227 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10492076915036881349245810184227 : Int) * 1099511627776 ≤ (163158477140 : Int) * 70705247865936184938405560320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082E2AtanValue.hi))) = N3.frac (163158477140) 1099511627776 := root129_rup_cert (163158477140 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082E2.g.lo = N3.frac (163158477137) (1099511627776) := by simp only [q11EdgeS005G035082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (163158477137 : Int) * 1099511627776 = (163158477137 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082E2AtanValue.lo))) = q11EdgeS005G035082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082E2.g.hi = N3.frac (40789619285) (274877906944) := by simp only [q11EdgeS005G035082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (163158477140 : Int) * 274877906944 = (40789619285 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082E2AtanValue.hi))) = q11EdgeS005G035082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082E2.l.lo = N3.frac (208348938627) (274877906944) := by simp only [q11EdgeS005G035082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (208348938627 : Int) * 274877906944 = (208348938627 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.lo) = q11EdgeS005G035082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082E2.l.hi = N3.frac (833395754509) (1099511627776) := by simp only [q11EdgeS005G035082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (833395754509 : Int) * 1099511627776 = (833395754509 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082E2LogValue.hi) = q11EdgeS005G035082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082E2.a.lo = N3.frac (-399386986829) (274877906944) := by simp only [q11EdgeS005G035082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-399386986829 : Int) * 274877906944 = (-399386986829 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082E2AtanValue.lo = q11EdgeS005G035082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082E2.a.hi = N3.frac (-798773973657) (549755813888) := by simp only [q11EdgeS005G035082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-798773973657 : Int) * 549755813888 = (-798773973657 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082E2AtanValue.hi = q11EdgeS005G035082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082E2_exact : edge (q11EdgeS005G035082X - 2) q11EdgeS005G035082Y = q11EdgeS005G035082E2 := by
  rw [q11EdgeS005G035082E2U_exact]
  exact q11EdgeS005G035082E2AtU_exact

end Li2Lean.P0.Q11Data
end
