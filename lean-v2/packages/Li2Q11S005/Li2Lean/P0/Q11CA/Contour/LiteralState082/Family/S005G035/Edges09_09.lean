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

def q11EdgeS005G035082F00U : Rat := ((97966397811597553269 : Rat) / 257224193286442405000)
def q11EdgeS005G035082F00LogArgument : Rat := ((13761545036159662799438654558227292586361 : Rat) / 66164285611861082016257581382184025000000)
def q11EdgeS005G035082F00AtanArgument : Rat := ((97966397811597553269 : Rat) / 64530070013750000000)
theorem q11EdgeS005G035082F00U_exact : q11EdgeS005G035082X + frequencyEdge 0 = q11EdgeS005G035082F00U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 2 + (1 : Int) * 257224193286442405000) * (257224193286442405000 : Int) = (97966397811597553269 : Int) * 257224193286442405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X + frequencyEdge 0) = N3.frac (97966397811597553269) (257224193286442405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082F00U = N3.frac (97966397811597553269) (257224193286442405000) := by simp only [q11EdgeS005G035082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (97966397811597553269 : Int) * 257224193286442405000 = (97966397811597553269 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X + frequencyEdge 0) = q11EdgeS005G035082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082F00LogArgument_exact : q11EdgeS005G035082F00U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082F00LogArgument := by
  have hBridge1 : q11EdgeS005G035082F00U = N3.frac (97966397811597553269) (257224193286442405000) := by simp only [q11EdgeS005G035082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (97966397811597553269 : Int) * (97966397811597553269 : Int) * (66164285611861082016257581382184025000000 : Int) = (9597415100180185874249592058227292586361 : Int) * 257224193286442405000 * 257224193286442405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F00U * q11EdgeS005G035082F00U) = N3.frac (9597415100180185874249592058227292586361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00U ^ 2) = (q11EdgeS005G035082F00U * q11EdgeS005G035082F00U) := pow_two q11EdgeS005G035082F00U
  have hBridge8 : (q11EdgeS005G035082F00U ^ 2) = N3.frac (9597415100180185874249592058227292586361) (66164285611861082016257581382184025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9597415100180185874249592058227292586361 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 66164285611861082016257581382184025000000) * (66164285611861082016257581382184025000000 : Int) = (13761545036159662799438654558227292586361 : Int) * 66164285611861082016257581382184025000000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082F00U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (13761545036159662799438654558227292586361) (66164285611861082016257581382184025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082F00LogArgument = N3.frac (13761545036159662799438654558227292586361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13761545036159662799438654558227292586361 : Int) * 66164285611861082016257581382184025000000 = (13761545036159662799438654558227292586361 : Int) * 66164285611861082016257581382184025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082F00U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082F00AtanArgument_exact : q11EdgeS005G035082F00U / q11EdgeS005G035082Y = q11EdgeS005G035082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G035082F00U = N3.frac (97966397811597553269) (257224193286442405000) := by simp only [q11EdgeS005G035082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (97966397811597553269 : Int) * 51444838657288481 * (64530070013750000000 : Int) = (97966397811597553269 : Int) * 257224193286442405000 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F00U / q11EdgeS005G035082Y) = N3.frac (97966397811597553269) (64530070013750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082F00AtanArgument = N3.frac (97966397811597553269) (64530070013750000000) := by simp only [q11EdgeS005G035082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (97966397811597553269 : Int) * 64530070013750000000 = (97966397811597553269 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082F00U / q11EdgeS005G035082Y) = q11EdgeS005G035082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082F00LogK : Int := -2
def q11EdgeS005G035082F00LogDown : Rat := ((457376019207 : Rat) / 549755813888)
def q11EdgeS005G035082F00LogUp : Rat := ((914752038415 : Rat) / 1099511627776)
def q11EdgeS005G035082F00LogY : Rat := ((-92379794681 : Rat) / 1007131833095)
theorem q11EdgeS005G035082F00LogK_exact : logRed q11EdgeS005G035082F00LogArgument = q11EdgeS005G035082F00LogK := by
  have hBridge1 : q11EdgeS005G035082F00LogArgument = N3.frac (13761545036159662799438654558227292586361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66164285611861082016257581382184025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (15361755333444143979995396909238095567241 : Int) * 13761545036159662799438654558227292586361 + (-3195099681054519628409593454515561582091 : Int) * 66164285611861082016257581382184025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082F00LogArgument.num = (13761545036159662799438654558227292586361 : Int) ∧ q11EdgeS005G035082F00LogArgument.den = (66164285611861082016257581382184025000000 : Nat) := N3.canonical hInt2 (15361755333444143979995396909238095567241) (-3195099681054519628409593454515561582091) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 13761545036159662799438654558227292586361 := by decide +kernel
  have hInt6 : (13761545036159662799438654558227292586361 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 13761545036159662799438654558227292586361 = 133 := N3.log2 hInt5 hInt6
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
  have hInt22 : (13761545036159662799438654558227292586361 : Int) * 4 * (16541071402965270504064395345546006250000 : Int) = (13761545036159662799438654558227292586361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082F00LogArgument / pow2z (-2 : Int)) = N3.frac (13761545036159662799438654558227292586361) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (13761545036159662799438654558227292586361 : Int) * 3 ≤ (4 : Int) * 16541071402965270504064395345546006250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082F00LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (16541071402965270504064395345546006250000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 16541071402965270504064395345546006250000 ≤ (13761545036159662799438654558227292586361 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082F00LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (133 : Int) - 135 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082F00LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13761545036159662799438654558227292586361 : Int) - (Nat.log2 66164285611861082016257581382184025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G035082F00LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G035082F00LogDown_exact : rdn (q11EdgeS005G035082F00LogArgument / pow2z q11EdgeS005G035082F00LogK) = q11EdgeS005G035082F00LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G035082F00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G035082F00LogK]
  have hBridge9 : pow2z q11EdgeS005G035082F00LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G035082F00LogArgument = N3.frac (13761545036159662799438654558227292586361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (13761545036159662799438654558227292586361 : Int) * 4 * (16541071402965270504064395345546006250000 : Int) = (13761545036159662799438654558227292586361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082F00LogArgument / pow2z q11EdgeS005G035082F00LogK) = N3.frac (13761545036159662799438654558227292586361) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (16541071402965270504064395345546006250000 : Nat) := by decide +kernel
  have hInt18 : (914752038414 : Int) * 16541071402965270504064395345546006250000 ≤ (13761545036159662799438654558227292586361 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (13761545036159662799438654558227292586361 : Int) * 1099511627776 < ((914752038414 : Int)+1) * 16541071402965270504064395345546006250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G035082F00LogArgument / pow2z q11EdgeS005G035082F00LogK)) = N3.frac (914752038414) 1099511627776 := root129_rdn_cert (914752038414 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082F00LogDown = N3.frac (457376019207) (549755813888) := by simp only [q11EdgeS005G035082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (914752038414 : Int) * 549755813888 = (457376019207 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G035082F00LogArgument / pow2z q11EdgeS005G035082F00LogK)) = q11EdgeS005G035082F00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G035082F00LogUp_exact : rup (q11EdgeS005G035082F00LogArgument / pow2z q11EdgeS005G035082F00LogK) = q11EdgeS005G035082F00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G035082F00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G035082F00LogK]
  have hBridge16 : pow2z q11EdgeS005G035082F00LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G035082F00LogArgument = N3.frac (13761545036159662799438654558227292586361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (66164285611861082016257581382184025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13761545036159662799438654558227292586361 : Int) * 4 * (16541071402965270504064395345546006250000 : Int) = (13761545036159662799438654558227292586361 : Int) * 66164285611861082016257581382184025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082F00LogArgument / pow2z q11EdgeS005G035082F00LogK) = N3.frac (13761545036159662799438654558227292586361) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (16541071402965270504064395345546006250000 : Nat) := by decide +kernel
  have hInt25 : ((914752038415 : Int)-1) * 16541071402965270504064395345546006250000 < (13761545036159662799438654558227292586361 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (13761545036159662799438654558227292586361 : Int) * 1099511627776 ≤ (914752038415 : Int) * 16541071402965270504064395345546006250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G035082F00LogArgument / pow2z q11EdgeS005G035082F00LogK)) = N3.frac (914752038415) 1099511627776 := root129_rup_cert (914752038415 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G035082F00LogUp = N3.frac (914752038415) (1099511627776) := by simp only [q11EdgeS005G035082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (914752038415 : Int) * 1099511627776 = (914752038415 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G035082F00LogArgument / pow2z q11EdgeS005G035082F00LogK)) = q11EdgeS005G035082F00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G035082F00LogY_exact : logCoordinate q11EdgeS005G035082F00LogDown = q11EdgeS005G035082F00LogY := by
  have hBridge1 : q11EdgeS005G035082F00LogDown = N3.frac (457376019207) (549755813888) := by simp only [q11EdgeS005G035082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457376019207 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-92379794681 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082F00LogDown - (1 : Rat)) = N3.frac (-92379794681) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((457376019207 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1007131833095 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082F00LogDown + (1 : Rat)) = N3.frac (1007131833095) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-92379794681 : Int) * 549755813888 * (1007131833095 : Int) = (-92379794681 : Int) * 549755813888 * (1007131833095 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082F00LogDown - (1 : Rat)) / (q11EdgeS005G035082F00LogDown + (1 : Rat))) = N3.frac (-92379794681) (1007131833095) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082F00LogDown = ((q11EdgeS005G035082F00LogDown - (1 : Rat)) / (q11EdgeS005G035082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082F00LogDown = N3.frac (-92379794681) (1007131833095) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-92379794681 : Int) * 1007131833095 = (-92379794681 : Int) * 1007131833095 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082F00LogDown = q11EdgeS005G035082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082F00LogH0 : Rat := ((746137594079421632909040293058376977259920488192848280302806497390889458600844008795472004655765559208008737223490250899388 : Rat) / 744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125)
def q11EdgeS005G035082F00LogH1 : Rat := ((245755152192746518618481404630528312603141974112535370304169719738827043586461902951269686280114183 : Rat) / 733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125)
def q11EdgeS005G035082F00LogH2 : Rat := ((145512544438551442726978165707659566678855082458665191868830712357241730528 : Rat) / 723187937982998790378832776178254904216634414847995876547386717589886453125)
def q11EdgeS005G035082F00LogH3 : Rat := ((102525677124267738459071340342786980963044436225423 : Rat) / 712981937200136185822740258991252626608798530783125)
def q11EdgeS005G035082F00LogH4 : Rat := ((11234266059753977753095124 : Rat) / 100417138394096198790623475)
def q11EdgeS005G035082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082F00LogP1 : Rat := ((8534026465303715891761 : Rat) / 1014314529233294937279025)
def q11EdgeS005G035082F00LogP2 : Rat := ((72829607710504235141351142252638179467681121 : Rat) / 1028833964213760729902944096668474208670704950625)
def q11EdgeS005G035082F00LogP3 : Rat := ((621529799659130710443273259144916635702306269826769596943299144081 : Rat) / 1043561238070705325221980918006139832924436385062043111900990934473140625)
def q11EdgeS005G035082F00LogP4 : Rat := ((5304151759265937939176654432317862052807248772579412625036276815124618742962948939816641 : Rat) / 1058499325919801894232852270140290446392396168086628973920845865557555705791297090792883687890625)
def q11EdgeS005G035082F00LogP5 : Rat := ((45265771489562778527582260571509306229900241260608809290623636914941883353361661280703033422042785641142594801 : Rat) / 1073651245464103883972453791096236125286710713942904381997725915218219466751186526840422225187788051163880393279306640625)
def q11EdgeS005G035082F00LogP6 : Rat := ((386299291864319157387522952766284033164518251679245125154854845102139126175978017094040559062509794160626408985801597775947197334561 : Rat) / 1089020057603663317448685306228473642247596454618765358922718797118764507357378247404944069667218106398352880870087494633751933488049551025390625)
theorem q11EdgeS005G035082F00LogH6_exact : hsum (q11EdgeS005G035082F00LogY ^ 2) 6 0 = q11EdgeS005G035082F00LogH6 := by
  have hBridge1 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge8 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082F00LogH5_exact : hsum (q11EdgeS005G035082F00LogY ^ 2) 5 1 = q11EdgeS005G035082F00LogH5 := by
  have hBridge1 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge8 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8534026465303715891761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1014314529233294937279025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH6)) = q11EdgeS005G035082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F00LogY ^ 2) 5 0 q11EdgeS005G035082F00LogH6 q11EdgeS005G035082F00LogH5 q11EdgeS005G035082F00LogH6_exact hBridge32
theorem q11EdgeS005G035082F00LogH4_exact : hsum (q11EdgeS005G035082F00LogY ^ 2) 4 2 = q11EdgeS005G035082F00LogH4 := by
  have hBridge1 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge8 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F00LogH4 = N3.frac (11234266059753977753095124) (100417138394096198790623475) := by simp only [q11EdgeS005G035082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11157459821566244310069275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8534026465303715891761 : Int) * (1 : Int) * (11157459821566244310069275 : Int) = (8534026465303715891761 : Int) * 1014314529233294937279025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH5) = N3.frac (8534026465303715891761) (11157459821566244310069275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11157459821566244310069275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100417138394096198790623475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11157459821566244310069275 + (8534026465303715891761 : Int) * 9) * (100417138394096198790623475 : Int) = (11234266059753977753095124 : Int) * 9 * 11157459821566244310069275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH5)) = N3.frac (11234266059753977753095124) (100417138394096198790623475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100417138394096198790623475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (100417138394096198790623475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11234266059753977753095124 : Int) * 100417138394096198790623475 = (11234266059753977753095124 : Int) * 100417138394096198790623475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH5)) = q11EdgeS005G035082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F00LogY ^ 2) 4 1 q11EdgeS005G035082F00LogH5 q11EdgeS005G035082F00LogH4 q11EdgeS005G035082F00LogH5_exact hBridge32
theorem q11EdgeS005G035082F00LogH3_exact : hsum (q11EdgeS005G035082F00LogY ^ 2) 3 3 = q11EdgeS005G035082F00LogH3 := by
  have hBridge1 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge8 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F00LogH3 = N3.frac (102525677124267738459071340342786980963044436225423) (712981937200136185822740258991252626608798530783125) := by simp only [q11EdgeS005G035082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F00LogH4 = N3.frac (11234266059753977753095124) (100417138394096198790623475) := by simp only [q11EdgeS005G035082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (100417138394096198790623475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (101854562457162312260391465570178946658399790111875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8534026465303715891761 : Int) * (11234266059753977753095124 : Int) * (101854562457162312260391465570178946658399790111875 : Int) = (95873523872203742668553538944004900663520873364 : Int) * 1014314529233294937279025 * 100417138394096198790623475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH4) = N3.frac (95873523872203742668553538944004900663520873364) (101854562457162312260391465570178946658399790111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (101854562457162312260391465570178946658399790111875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (712981937200136185822740258991252626608798530783125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 101854562457162312260391465570178946658399790111875 + (95873523872203742668553538944004900663520873364 : Int) * 7) * (712981937200136185822740258991252626608798530783125 : Int) = (102525677124267738459071340342786980963044436225423 : Int) * 7 * 101854562457162312260391465570178946658399790111875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH4)) = N3.frac (102525677124267738459071340342786980963044436225423) (712981937200136185822740258991252626608798530783125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (712981937200136185822740258991252626608798530783125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (712981937200136185822740258991252626608798530783125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (102525677124267738459071340342786980963044436225423 : Int) * 712981937200136185822740258991252626608798530783125 = (102525677124267738459071340342786980963044436225423 : Int) * 712981937200136185822740258991252626608798530783125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH4)) = q11EdgeS005G035082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F00LogY ^ 2) 3 2 q11EdgeS005G035082F00LogH4 q11EdgeS005G035082F00LogH3 q11EdgeS005G035082F00LogH4_exact hBridge32
theorem q11EdgeS005G035082F00LogH2_exact : hsum (q11EdgeS005G035082F00LogY ^ 2) 2 4 = q11EdgeS005G035082F00LogH2 := by
  have hBridge1 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge8 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F00LogH2 = N3.frac (145512544438551442726978165707659566678855082458665191868830712357241730528) (723187937982998790378832776178254904216634414847995876547386717589886453125) := by simp only [q11EdgeS005G035082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F00LogH3 = N3.frac (102525677124267738459071340342786980963044436225423) (712981937200136185822740258991252626608798530783125) := by simp only [q11EdgeS005G035082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (712981937200136185822740258991252626608798530783125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (723187937982998790378832776178254904216634414847995876547386717589886453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8534026465303715891761 : Int) * (102525677124267738459071340342786980963044436225423 : Int) * (723187937982998790378832776178254904216634414847995876547386717589886453125 : Int) = (874956841951684651211610472008585835528199489066016559353368839264439903 : Int) * 1014314529233294937279025 * 712981937200136185822740258991252626608798530783125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH3) = N3.frac (874956841951684651211610472008585835528199489066016559353368839264439903) (723187937982998790378832776178254904216634414847995876547386717589886453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (723187937982998790378832776178254904216634414847995876547386717589886453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (723187937982998790378832776178254904216634414847995876547386717589886453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 723187937982998790378832776178254904216634414847995876547386717589886453125 + (874956841951684651211610472008585835528199489066016559353368839264439903 : Int) * 5) * (723187937982998790378832776178254904216634414847995876547386717589886453125 : Int) = (145512544438551442726978165707659566678855082458665191868830712357241730528 : Int) * 5 * 723187937982998790378832776178254904216634414847995876547386717589886453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH3)) = N3.frac (145512544438551442726978165707659566678855082458665191868830712357241730528) (723187937982998790378832776178254904216634414847995876547386717589886453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (723187937982998790378832776178254904216634414847995876547386717589886453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (723187937982998790378832776178254904216634414847995876547386717589886453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (145512544438551442726978165707659566678855082458665191868830712357241730528 : Int) * 723187937982998790378832776178254904216634414847995876547386717589886453125 = (145512544438551442726978165707659566678855082458665191868830712357241730528 : Int) * 723187937982998790378832776178254904216634414847995876547386717589886453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH3)) = q11EdgeS005G035082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F00LogY ^ 2) 2 3 q11EdgeS005G035082F00LogH3 q11EdgeS005G035082F00LogH2 q11EdgeS005G035082F00LogH3_exact hBridge32
theorem q11EdgeS005G035082F00LogH1_exact : hsum (q11EdgeS005G035082F00LogY ^ 2) 1 5 = q11EdgeS005G035082F00LogH1 := by
  have hBridge1 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge8 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F00LogH1 = N3.frac (245755152192746518618481404630528312603141974112535370304169719738827043586461902951269686280114183) (733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125) := by simp only [q11EdgeS005G035082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F00LogH2 = N3.frac (145512544438551442726978165707659566678855082458665191868830712357241730528) (723187937982998790378832776178254904216634414847995876547386717589886453125) := by simp only [q11EdgeS005G035082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (723187937982998790378832776178254904216634414847995876547386717589886453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8534026465303715891761 : Int) * (145512544438551442726978165707659566678855082458665191868830712357241730528 : Int) * (733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 : Int) = (1241807905272281050692530228121219486498459284524077328454324795031675548672274978113554377379808 : Int) * 1014314529233294937279025 * 723187937982998790378832776178254904216634414847995876547386717589886453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH2) = N3.frac (1241807905272281050692530228121219486498459284524077328454324795031675548672274978113554377379808) (733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 + (1241807905272281050692530228121219486498459284524077328454324795031675548672274978113554377379808 : Int) * 3) * (733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 : Int) = (245755152192746518618481404630528312603141974112535370304169719738827043586461902951269686280114183 : Int) * 3 * 733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH2)) = N3.frac (245755152192746518618481404630528312603141974112535370304169719738827043586461902951269686280114183) (733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (245755152192746518618481404630528312603141974112535370304169719738827043586461902951269686280114183 : Int) * 733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 = (245755152192746518618481404630528312603141974112535370304169719738827043586461902951269686280114183 : Int) * 733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH2)) = q11EdgeS005G035082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F00LogY ^ 2) 1 4 q11EdgeS005G035082F00LogH2 q11EdgeS005G035082F00LogH1 q11EdgeS005G035082F00LogH2_exact hBridge32
theorem q11EdgeS005G035082F00LogH0_exact : hsum (q11EdgeS005G035082F00LogY ^ 2) 0 6 = q11EdgeS005G035082F00LogH0 := by
  have hBridge1 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge8 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082F00LogH0 = N3.frac (746137594079421632909040293058376977259920488192848280302806497390889458600844008795472004655765559208008737223490250899388) (744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125) := by simp only [q11EdgeS005G035082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082F00LogH1 = N3.frac (245755152192746518618481404630528312603141974112535370304169719738827043586461902951269686280114183) (733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125) := by simp only [q11EdgeS005G035082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8534026465303715891761 : Int) * (245755152192746518618481404630528312603141974112535370304169719738827043586461902951269686280114183 : Int) * (744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 : Int) = (2097280972797641316129815828685342436229963430415543578382438144663368142271745695059402600628439751439624680930748946263 : Int) * 1014314529233294937279025 * 733540032862422712703366623207221279349930544484033878927146184831386104113368883919468395708203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH1) = N3.frac (2097280972797641316129815828685342436229963430415543578382438144663368142271745695059402600628439751439624680930748946263) (744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 + (2097280972797641316129815828685342436229963430415543578382438144663368142271745695059402600628439751439624680930748946263 : Int) * 1) * (744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 : Int) = (746137594079421632909040293058376977259920488192848280302806497390889458600844008795472004655765559208008737223490250899388 : Int) * 1 * 744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH1)) = N3.frac (746137594079421632909040293058376977259920488192848280302806497390889458600844008795472004655765559208008737223490250899388) (744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (746137594079421632909040293058376977259920488192848280302806497390889458600844008795472004655765559208008737223490250899388 : Int) * 744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 = (746137594079421632909040293058376977259920488192848280302806497390889458600844008795472004655765559208008737223490250899388 : Int) * 744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082F00LogY ^ 2) * q11EdgeS005G035082F00LogH1)) = q11EdgeS005G035082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082F00LogY ^ 2) 0 5 q11EdgeS005G035082F00LogH1 q11EdgeS005G035082F00LogH0 q11EdgeS005G035082F00LogH1_exact hBridge32
theorem q11EdgeS005G035082F00LogP0_exact : (q11EdgeS005G035082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082F00LogP0 := by
  have hBridge1 : q11EdgeS005G035082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082F00LogP1_exact : (q11EdgeS005G035082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082F00LogP1 := by
  have hBridge1 : q11EdgeS005G035082F00LogP1 = N3.frac (8534026465303715891761) (1014314529233294937279025) := by simp only [q11EdgeS005G035082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge10 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8534026465303715891761 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1 * 1014314529233294937279025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F00LogP0 * (q11EdgeS005G035082F00LogY ^ 2)) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8534026465303715891761 : Int) * 1014314529233294937279025 = (8534026465303715891761 : Int) * 1014314529233294937279025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F00LogP0 * (q11EdgeS005G035082F00LogY ^ 2)) = q11EdgeS005G035082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F00LogY ^ 2) 0 q11EdgeS005G035082F00LogP0 q11EdgeS005G035082F00LogP1 q11EdgeS005G035082F00LogP0_exact hBridge19
theorem q11EdgeS005G035082F00LogP2_exact : (q11EdgeS005G035082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082F00LogP2 := by
  have hBridge1 : q11EdgeS005G035082F00LogP2 = N3.frac (72829607710504235141351142252638179467681121) (1028833964213760729902944096668474208670704950625) := by simp only [q11EdgeS005G035082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F00LogP1 = N3.frac (8534026465303715891761) (1014314529233294937279025) := by simp only [q11EdgeS005G035082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge10 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge9.trans hBridge8
  have hInt11 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1028833964213760729902944096668474208670704950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8534026465303715891761 : Int) * (8534026465303715891761 : Int) * (1028833964213760729902944096668474208670704950625 : Int) = (72829607710504235141351142252638179467681121 : Int) * 1014314529233294937279025 * 1014314529233294937279025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F00LogP1 * (q11EdgeS005G035082F00LogY ^ 2)) = N3.frac (72829607710504235141351142252638179467681121) (1028833964213760729902944096668474208670704950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1028833964213760729902944096668474208670704950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1028833964213760729902944096668474208670704950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (72829607710504235141351142252638179467681121 : Int) * 1028833964213760729902944096668474208670704950625 = (72829607710504235141351142252638179467681121 : Int) * 1028833964213760729902944096668474208670704950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F00LogP1 * (q11EdgeS005G035082F00LogY ^ 2)) = q11EdgeS005G035082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F00LogY ^ 2) 1 q11EdgeS005G035082F00LogP1 q11EdgeS005G035082F00LogP2 q11EdgeS005G035082F00LogP1_exact hBridge19
theorem q11EdgeS005G035082F00LogP3_exact : (q11EdgeS005G035082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082F00LogP3 := by
  have hBridge1 : q11EdgeS005G035082F00LogP3 = N3.frac (621529799659130710443273259144916635702306269826769596943299144081) (1043561238070705325221980918006139832924436385062043111900990934473140625) := by simp only [q11EdgeS005G035082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F00LogP2 = N3.frac (72829607710504235141351142252638179467681121) (1028833964213760729902944096668474208670704950625) := by simp only [q11EdgeS005G035082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge10 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge9.trans hBridge8
  have hInt11 : (1028833964213760729902944096668474208670704950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1043561238070705325221980918006139832924436385062043111900990934473140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (72829607710504235141351142252638179467681121 : Int) * (8534026465303715891761 : Int) * (1043561238070705325221980918006139832924436385062043111900990934473140625 : Int) = (621529799659130710443273259144916635702306269826769596943299144081 : Int) * 1028833964213760729902944096668474208670704950625 * 1014314529233294937279025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F00LogP2 * (q11EdgeS005G035082F00LogY ^ 2)) = N3.frac (621529799659130710443273259144916635702306269826769596943299144081) (1043561238070705325221980918006139832924436385062043111900990934473140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1043561238070705325221980918006139832924436385062043111900990934473140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1043561238070705325221980918006139832924436385062043111900990934473140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (621529799659130710443273259144916635702306269826769596943299144081 : Int) * 1043561238070705325221980918006139832924436385062043111900990934473140625 = (621529799659130710443273259144916635702306269826769596943299144081 : Int) * 1043561238070705325221980918006139832924436385062043111900990934473140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F00LogP2 * (q11EdgeS005G035082F00LogY ^ 2)) = q11EdgeS005G035082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F00LogY ^ 2) 2 q11EdgeS005G035082F00LogP2 q11EdgeS005G035082F00LogP3 q11EdgeS005G035082F00LogP2_exact hBridge19
theorem q11EdgeS005G035082F00LogP4_exact : (q11EdgeS005G035082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082F00LogP4 := by
  have hBridge1 : q11EdgeS005G035082F00LogP4 = N3.frac (5304151759265937939176654432317862052807248772579412625036276815124618742962948939816641) (1058499325919801894232852270140290446392396168086628973920845865557555705791297090792883687890625) := by simp only [q11EdgeS005G035082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F00LogP3 = N3.frac (621529799659130710443273259144916635702306269826769596943299144081) (1043561238070705325221980918006139832924436385062043111900990934473140625) := by simp only [q11EdgeS005G035082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge10 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge9.trans hBridge8
  have hInt11 : (1043561238070705325221980918006139832924436385062043111900990934473140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1058499325919801894232852270140290446392396168086628973920845865557555705791297090792883687890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (621529799659130710443273259144916635702306269826769596943299144081 : Int) * (8534026465303715891761 : Int) * (1058499325919801894232852270140290446392396168086628973920845865557555705791297090792883687890625 : Int) = (5304151759265937939176654432317862052807248772579412625036276815124618742962948939816641 : Int) * 1043561238070705325221980918006139832924436385062043111900990934473140625 * 1014314529233294937279025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F00LogP3 * (q11EdgeS005G035082F00LogY ^ 2)) = N3.frac (5304151759265937939176654432317862052807248772579412625036276815124618742962948939816641) (1058499325919801894232852270140290446392396168086628973920845865557555705791297090792883687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1058499325919801894232852270140290446392396168086628973920845865557555705791297090792883687890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1058499325919801894232852270140290446392396168086628973920845865557555705791297090792883687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5304151759265937939176654432317862052807248772579412625036276815124618742962948939816641 : Int) * 1058499325919801894232852270140290446392396168086628973920845865557555705791297090792883687890625 = (5304151759265937939176654432317862052807248772579412625036276815124618742962948939816641 : Int) * 1058499325919801894232852270140290446392396168086628973920845865557555705791297090792883687890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F00LogP3 * (q11EdgeS005G035082F00LogY ^ 2)) = q11EdgeS005G035082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F00LogY ^ 2) 3 q11EdgeS005G035082F00LogP3 q11EdgeS005G035082F00LogP4 q11EdgeS005G035082F00LogP3_exact hBridge19
theorem q11EdgeS005G035082F00LogP5_exact : (q11EdgeS005G035082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082F00LogP5 := by
  have hBridge1 : q11EdgeS005G035082F00LogP5 = N3.frac (45265771489562778527582260571509306229900241260608809290623636914941883353361661280703033422042785641142594801) (1073651245464103883972453791096236125286710713942904381997725915218219466751186526840422225187788051163880393279306640625) := by simp only [q11EdgeS005G035082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F00LogP4 = N3.frac (5304151759265937939176654432317862052807248772579412625036276815124618742962948939816641) (1058499325919801894232852270140290446392396168086628973920845865557555705791297090792883687890625) := by simp only [q11EdgeS005G035082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge10 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge9.trans hBridge8
  have hInt11 : (1058499325919801894232852270140290446392396168086628973920845865557555705791297090792883687890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1073651245464103883972453791096236125286710713942904381997725915218219466751186526840422225187788051163880393279306640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5304151759265937939176654432317862052807248772579412625036276815124618742962948939816641 : Int) * (8534026465303715891761 : Int) * (1073651245464103883972453791096236125286710713942904381997725915218219466751186526840422225187788051163880393279306640625 : Int) = (45265771489562778527582260571509306229900241260608809290623636914941883353361661280703033422042785641142594801 : Int) * 1058499325919801894232852270140290446392396168086628973920845865557555705791297090792883687890625 * 1014314529233294937279025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F00LogP4 * (q11EdgeS005G035082F00LogY ^ 2)) = N3.frac (45265771489562778527582260571509306229900241260608809290623636914941883353361661280703033422042785641142594801) (1073651245464103883972453791096236125286710713942904381997725915218219466751186526840422225187788051163880393279306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1073651245464103883972453791096236125286710713942904381997725915218219466751186526840422225187788051163880393279306640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1073651245464103883972453791096236125286710713942904381997725915218219466751186526840422225187788051163880393279306640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45265771489562778527582260571509306229900241260608809290623636914941883353361661280703033422042785641142594801 : Int) * 1073651245464103883972453791096236125286710713942904381997725915218219466751186526840422225187788051163880393279306640625 = (45265771489562778527582260571509306229900241260608809290623636914941883353361661280703033422042785641142594801 : Int) * 1073651245464103883972453791096236125286710713942904381997725915218219466751186526840422225187788051163880393279306640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F00LogP4 * (q11EdgeS005G035082F00LogY ^ 2)) = q11EdgeS005G035082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F00LogY ^ 2) 4 q11EdgeS005G035082F00LogP4 q11EdgeS005G035082F00LogP5 q11EdgeS005G035082F00LogP4_exact hBridge19
theorem q11EdgeS005G035082F00LogP6_exact : (q11EdgeS005G035082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082F00LogP6 := by
  have hBridge1 : q11EdgeS005G035082F00LogP6 = N3.frac (386299291864319157387522952766284033164518251679245125154854845102139126175978017094040559062509794160626408985801597775947197334561) (1089020057603663317448685306228473642247596454618765358922718797118764507357378247404944069667218106398352880870087494633751933488049551025390625) := by simp only [q11EdgeS005G035082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082F00LogP5 = N3.frac (45265771489562778527582260571509306229900241260608809290623636914941883353361661280703033422042785641142594801) (1073651245464103883972453791096236125286710713942904381997725915218219466751186526840422225187788051163880393279306640625) := by simp only [q11EdgeS005G035082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge10 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge9.trans hBridge8
  have hInt11 : (1073651245464103883972453791096236125286710713942904381997725915218219466751186526840422225187788051163880393279306640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1089020057603663317448685306228473642247596454618765358922718797118764507357378247404944069667218106398352880870087494633751933488049551025390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45265771489562778527582260571509306229900241260608809290623636914941883353361661280703033422042785641142594801 : Int) * (8534026465303715891761 : Int) * (1089020057603663317448685306228473642247596454618765358922718797118764507357378247404944069667218106398352880870087494633751933488049551025390625 : Int) = (386299291864319157387522952766284033164518251679245125154854845102139126175978017094040559062509794160626408985801597775947197334561 : Int) * 1073651245464103883972453791096236125286710713942904381997725915218219466751186526840422225187788051163880393279306640625 * 1014314529233294937279025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082F00LogP5 * (q11EdgeS005G035082F00LogY ^ 2)) = N3.frac (386299291864319157387522952766284033164518251679245125154854845102139126175978017094040559062509794160626408985801597775947197334561) (1089020057603663317448685306228473642247596454618765358922718797118764507357378247404944069667218106398352880870087494633751933488049551025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1089020057603663317448685306228473642247596454618765358922718797118764507357378247404944069667218106398352880870087494633751933488049551025390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1089020057603663317448685306228473642247596454618765358922718797118764507357378247404944069667218106398352880870087494633751933488049551025390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (386299291864319157387522952766284033164518251679245125154854845102139126175978017094040559062509794160626408985801597775947197334561 : Int) * 1089020057603663317448685306228473642247596454618765358922718797118764507357378247404944069667218106398352880870087494633751933488049551025390625 = (386299291864319157387522952766284033164518251679245125154854845102139126175978017094040559062509794160626408985801597775947197334561 : Int) * 1089020057603663317448685306228473642247596454618765358922718797118764507357378247404944069667218106398352880870087494633751933488049551025390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082F00LogP5 * (q11EdgeS005G035082F00LogY ^ 2)) = q11EdgeS005G035082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F00LogY ^ 2) 5 q11EdgeS005G035082F00LogP5 q11EdgeS005G035082F00LogP6 q11EdgeS005G035082F00LogP5_exact hBridge19
def q11EdgeS005G035082F00LogPositive : QI := ⟨((-863261056513 : Rat) / 549755813888), ((-1686056751 : Rat) / 1073741824)⟩
theorem q11EdgeS005G035082F00LogPositive_exact : logPos q11EdgeS005G035082F00LogArgument q11EdgeS005G035082F00LogK = q11EdgeS005G035082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082F00LogArgument q11EdgeS005G035082F00LogK q11EdgeS005G035082F00LogDown q11EdgeS005G035082F00LogUp q11EdgeS005G035082F00LogY q11EdgeS005G035082F00LogH0 q11EdgeS005G035082F00LogP6 q11EdgeS005G035082F00LogPositive
    q11EdgeS005G035082F00LogDown_exact q11EdgeS005G035082F00LogUp_exact q11EdgeS005G035082F00LogY_exact q11EdgeS005G035082F00LogH0_exact q11EdgeS005G035082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F00LogDown = N3.frac (457376019207) (549755813888) := by simp only [q11EdgeS005G035082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082F00LogUp = N3.frac (914752038415) (1099511627776) := by simp only [q11EdgeS005G035082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082F00LogY = N3.frac (-92379794681) (1007131833095) := by simp only [q11EdgeS005G035082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082F00LogH0 = N3.frac (746137594079421632909040293058376977259920488192848280302806497390889458600844008795472004655765559208008737223490250899388) (744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125) := by simp only [q11EdgeS005G035082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082F00LogP6 = N3.frac (386299291864319157387522952766284033164518251679245125154854845102139126175978017094040559062509794160626408985801597775947197334561) (1089020057603663317448685306228473642247596454618765358922718797118764507357378247404944069667218106398352880870087494633751933488049551025390625) := by simp only [q11EdgeS005G035082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (457376019207 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1007131833095 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-92379794681 : Int) * 1 < (0 : Int) * 1007131833095 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G035082F00LogY) = N3.frac (92379794681) (1007131833095) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-92379794681) (1007131833095))
  have hInt18 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-92379794681 : Int) * (746137594079421632909040293058376977259920488192848280302806497390889458600844008795472004655765559208008737223490250899388 : Int) * (749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875 : Int) = (-68928037744832291655366895021488934706368860669640608866957200737043130385513219065834661912583098442506996115560111388290639028555228 : Int) * 1007131833095 * 744040313106623991592910477229691634823690524762432736724424059246226090458572263100412602055137119456569112542559501953125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogH0) = N3.frac (-68928037744832291655366895021488934706368860669640608866957200737043130385513219065834661912583098442506996115560111388290639028555228) (749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-68928037744832291655366895021488934706368860669640608866957200737043130385513219065834661912583098442506996115560111388290639028555228 : Int) * (749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875 : Int) = (-137856075489664583310733790042977869412737721339281217733914401474086260771026438131669323825166196885013992231120222776581278057110456 : Int) * 1 * 749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogH0)) = N3.frac (-137856075489664583310733790042977869412737721339281217733914401474086260771026438131669323825166196885013992231120222776581278057110456) (749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1089020057603663317448685306228473642247596454618765358922718797118764507357378247404944069667218106398352880870087494633751933488049551025390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1096786766891599929889303331059674080200713053198020135317523396583434702716460968582219747649894758126147885199365377023526560431319861600393397044677734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (92379794681 : Int) * (386299291864319157387522952766284033164518251679245125154854845102139126175978017094040559062509794160626408985801597775947197334561 : Int) * (1096786766891599929889303331059674080200713053198020135317523396583434702716460968582219747649894758126147885199365377023526560431319861600393397044677734375 : Int) = (35686249267841497469314294727724179963066790784405748130875638920893670950033601893516975114881108629110240396454685046743748330064135645270041 : Int) * 1007131833095 * 1089020057603663317448685306228473642247596454618765358922718797118764507357378247404944069667218106398352880870087494633751933488049551025390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G035082F00LogY) * q11EdgeS005G035082F00LogP6) = N3.frac (35686249267841497469314294727724179963066790784405748130875638920893670950033601893516975114881108629110240396454685046743748330064135645270041) (1096786766891599929889303331059674080200713053198020135317523396583434702716460968582219747649894758126147885199365377023526560431319861600393397044677734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1007131833095 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-92379794681 : Int) * (-92379794681 : Int) * (1014314529233294937279025 : Int) = (8534026465303715891761 : Int) * 1007131833095 * 1007131833095 := by decide +kernel
  have hBridge37 : (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) = N3.frac (8534026465303715891761) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G035082F00LogY ^ 2) = (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogY) := pow_two q11EdgeS005G035082F00LogY
  have hBridge39 : (q11EdgeS005G035082F00LogY ^ 2) = N3.frac (8534026465303715891761) (1014314529233294937279025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1014314529233294937279025 - (8534026465303715891761 : Int) * 1) * (1014314529233294937279025 : Int) = (1005780502767991221387264 : Int) * 1 * 1014314529233294937279025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G035082F00LogY ^ 2)) = N3.frac (1005780502767991221387264) (1014314529233294937279025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1096786766891599929889303331059674080200713053198020135317523396583434702716460968582219747649894758126147885199365377023526560431319861600393397044677734375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1014314529233294937279025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1087558852841583413238055827701192468519217910390355759830032484635144717331248179498873896065238747124470296551159269224325036967280398386279219200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1005780502767991221387264 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (35686249267841497469314294727724179963066790784405748130875638920893670950033601893516975114881108629110240396454685046743748330064135645270041 : Int) * 1014314529233294937279025 * (1087558852841583413238055827701192468519217910390355759830032484635144717331248179498873896065238747124470296551159269224325036967280398386279219200000000000 : Int) = (35686249267841497469314294727724179963066790784405748130875638920893670950033601893516975114881108629110240396454685046743748330064135645270041 : Int) * 1096786766891599929889303331059674080200713053198020135317523396583434702716460968582219747649894758126147885199365377023526560431319861600393397044677734375 * (1005780502767991221387264 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G035082F00LogY) * q11EdgeS005G035082F00LogP6) / ((1 : Rat) - (q11EdgeS005G035082F00LogY ^ 2))) = N3.frac (35686249267841497469314294727724179963066790784405748130875638920893670950033601893516975114881108629110240396454685046743748330064135645270041) (1087558852841583413238055827701192468519217910390355759830032484635144717331248179498873896065238747124470296551159269224325036967280398386279219200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1087558852841583413238055827701192468519217910390355759830032484635144717331248179498873896065238747124470296551159269224325036967280398386279219200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (543779426420791706619027913850596234259608955195177879915016242317572358665624089749436948032619373562235148275579634612162518483640199193139609600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (35686249267841497469314294727724179963066790784405748130875638920893670950033601893516975114881108629110240396454685046743748330064135645270041 : Int) * (543779426420791706619027913850596234259608955195177879915016242317572358665624089749436948032619373562235148275579634612162518483640199193139609600000000000 : Int) = (35686249267841497469314294727724179963066790784405748130875638920893670950033601893516975114881108629110240396454685046743748330064135645270041 : Int) * 1 * 1087558852841583413238055827701192468519217910390355759830032484635144717331248179498873896065238747124470296551159269224325036967280398386279219200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G035082F00LogY) * q11EdgeS005G035082F00LogP6) / ((1 : Rat) - (q11EdgeS005G035082F00LogY ^ 2)))) = N3.frac (35686249267841497469314294727724179963066790784405748130875638920893670950033601893516975114881108629110240396454685046743748330064135645270041) (543779426420791706619027913850596234259608955195177879915016242317572358665624089749436948032619373562235148275579634612162518483640199193139609600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS005G035082F00LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G035082F00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G035082F00LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G035082F00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((914752038415 : Int) * 549755813888 - (457376019207 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G035082F00LogUp - q11EdgeS005G035082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (914752038414 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (457376019207 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (914752038414 : Int) = (1 : Int) * 1099511627776 * (457376019207 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082F00LogUp - q11EdgeS005G035082F00LogDown) / q11EdgeS005G035082F00LogDown) = N3.frac (1) (914752038414) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (543779426420791706619027913850596234259608955195177879915016242317572358665624089749436948032619373562235148275579634612162518483640199193139609600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (25122609500640576845799089619897546022793933730017218052073750395071842970351832946423986999107015058575263850331779119081908353944177202723049963520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-137856075489664583310733790042977869412737721339281217733914401474086260771026438131669323825166196885013992231120222776581278057110456 : Int) * 543779426420791706619027913850596234259608955195177879915016242317572358665624089749436948032619373562235148275579634612162518483640199193139609600000000000 - (35686249267841497469314294727724179963066790784405748130875638920893670950033601893516975114881108629110240396454685046743748330064135645270041 : Int) * 749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875) * (25122609500640576845799089619897546022793933730017218052073750395071842970351832946423986999107015058575263850331779119081908353944177202723049963520000000000 : Int) = (-4621765097188881911544608436299249456587954771661932108266057136437219626240152355620153284078436585776866723175919968197061021897604461149503993093998130307 : Int) * 749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875 * 543779426420791706619027913850596234259608955195177879915016242317572358665624089749436948032619373562235148275579634612162518483640199193139609600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F00LogY) * q11EdgeS005G035082F00LogP6) / ((1 : Rat) - (q11EdgeS005G035082F00LogY ^ 2))))) = N3.frac (-4621765097188881911544608436299249456587954771661932108266057136437219626240152355620153284078436585776866723175919968197061021897604461149503993093998130307) (25122609500640576845799089619897546022793933730017218052073750395071842970351832946423986999107015058575263850331779119081908353944177202723049963520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G035082F00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25122609500640576845799089619897546022793933730017218052073750395071842970351832946423986999107015058575263850331779119081908353944177202723049963520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1226689917023465666298783672846559864394235045410996975198913593509367332536710593087108740190772219656995305191981402298921306344930527476711424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4621765097188881911544608436299249456587954771661932108266057136437219626240152355620153284078436585776866723175919968197061021897604461149503993093998130307 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 25122609500640576845799089619897546022793933730017218052073750395071842970351832946423986999107015058575263850331779119081908353944177202723049963520000000000) * (1226689917023465666298783672846559864394235045410996975198913593509367332536710593087108740190772219656995305191981402298921306344930527476711424000000000000000000000 : Int) = (-1926225438698432845726075420495689292342778485262844394695402328439702643256491762385558556087474054276328042370086548416802497685195427480245484788883775657947266839 : Int) * 25122609500640576845799089619897546022793933730017218052073750395071842970351832946423986999107015058575263850331779119081908353944177202723049963520000000000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F00LogY) * q11EdgeS005G035082F00LogP6) / ((1 : Rat) - (q11EdgeS005G035082F00LogY ^ 2))))) + ((q11EdgeS005G035082F00LogK : Rat) * L2.hi)) = N3.frac (-1926225438698432845726075420495689292342778485262844394695402328439702643256491762385558556087474054276328042370086548416802497685195427480245484788883775657947266839) (1226689917023465666298783672846559864394235045410996975198913593509367332536710593087108740190772219656995305191981402298921306344930527476711424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (543779426420791706619027913850596234259608955195177879915016242317572358665624089749436948032619373562235148275579634612162518483640199193139609600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (125613047503202884228995448099487730113969668650086090260368751975359214851759164732119934995535075292876319251658895595409541769720886013615249817600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-137856075489664583310733790042977869412737721339281217733914401474086260771026438131669323825166196885013992231120222776581278057110456 : Int) * 543779426420791706619027913850596234259608955195177879915016242317572358665624089749436948032619373562235148275579634612162518483640199193139609600000000000 + (35686249267841497469314294727724179963066790784405748130875638920893670950033601893516975114881108629110240396454685046743748330064135645270041 : Int) * 749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875) * (125613047503202884228995448099487730113969668650086090260368751975359214851759164732119934995535075292876319251658895595409541769720886013615249817600000000000 : Int) = (-23108825485927922510561299409665424078775565287166723683987890226549633586019308902121850896317378086381258543692950909922143044996426694019030334801875892593 : Int) * 749346684435651974839873797938570593541570775336971371528906728646772566444357172492841171958629011379872440554545307405161014013671875 * 543779426420791706619027913850596234259608955195177879915016242317572358665624089749436948032619373562235148275579634612162518483640199193139609600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F00LogY) * q11EdgeS005G035082F00LogP6) / ((1 : Rat) - (q11EdgeS005G035082F00LogY ^ 2))))) = N3.frac (-23108825485927922510561299409665424078775565287166723683987890226549633586019308902121850896317378086381258543692950909922143044996426694019030334801875892593) (125613047503202884228995448099487730113969668650086090260368751975359214851759164732119934995535075292876319251658895595409541769720886013615249817600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (125613047503202884228995448099487730113969668650086090260368751975359214851759164732119934995535075292876319251658895595409541769720886013615249817600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (914752038414 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (125613047503202884228995448099487730113969668650086090260368751975359214851759164732119934995535075292876319251658895595409541769720886013615249817600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-23108825485927922510561299409665424078775565287166723683987890226549633586019308902121850896317378086381258543692950909922143044996426694019030334801875892593 : Int) * 914752038414 + (1 : Int) * 125613047503202884228995448099487730113969668650086090260368751975359214851759164732119934995535075292876319251658895595409541769720886013615249817600000000000) * (125613047503202884228995448099487730113969668650086090260368751975359214851759164732119934995535075292876319251658895595409541769720886013615249817600000000000 : Int) = (-23108825485790603278432567358534754306021923776073460524668779595279023669510626896411834851107787318266714591954354047422581393819661545142105816401875892593 : Int) * 125613047503202884228995448099487730113969668650086090260368751975359214851759164732119934995535075292876319251658895595409541769720886013615249817600000000000 * 914752038414 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F00LogY) * q11EdgeS005G035082F00LogP6) / ((1 : Rat) - (q11EdgeS005G035082F00LogY ^ 2))))) + ((q11EdgeS005G035082F00LogUp - q11EdgeS005G035082F00LogDown) / q11EdgeS005G035082F00LogDown)) = N3.frac (-23108825485790603278432567358534754306021923776073460524668779595279023669510626896411834851107787318266714591954354047422581393819661545142105816401875892593) (125613047503202884228995448099487730113969668650086090260368751975359214851759164732119934995535075292876319251658895595409541769720886013615249817600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G035082F00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (125613047503202884228995448099487730113969668650086090260368751975359214851759164732119934995535075292876319251658895595409541769720886013615249817600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1226689917023465666298783672846559864394235045410996975198913593509367332536710593087108740190772219656995305191981402298921306344930527476711424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-23108825485790603278432567358534754306021923776073460524668779595279023669510626896411834851107787318266714591954354047422581393819661545142105816401875892593 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 125613047503202884228995448099487730113969668650086090260368751975359214851759164732119934995535075292876319251658895595409541769720886013615249817600000000000) * (1226689917023465666298783672846559864394235045410996975198913593509367332536710593087108740190772219656995305191981402298921306344930527476711424000000000000000000000 : Int) = (-1926225438696930831277425997468659031157467538207813384178903837968928750266151211744546349066107707205216139109185025524727533288987629122860394626700606410200875241 : Int) * 125613047503202884228995448099487730113969668650086090260368751975359214851759164732119934995535075292876319251658895595409541769720886013615249817600000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F00LogY) * q11EdgeS005G035082F00LogP6) / ((1 : Rat) - (q11EdgeS005G035082F00LogY ^ 2))))) + ((q11EdgeS005G035082F00LogUp - q11EdgeS005G035082F00LogDown) / q11EdgeS005G035082F00LogDown)) + ((q11EdgeS005G035082F00LogK : Rat) * L2.lo)) = N3.frac (-1926225438696930831277425997468659031157467538207813384178903837968928750266151211744546349066107707205216139109185025524727533288987629122860394626700606410200875241) (1226689917023465666298783672846559864394235045410996975198913593509367332536710593087108740190772219656995305191981402298921306344930527476711424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1226689917023465666298783672846559864394235045410996975198913593509367332536710593087108740190772219656995305191981402298921306344930527476711424000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1726522113026 : Int) * 1226689917023465666298783672846559864394235045410996975198913593509367332536710593087108740190772219656995305191981402298921306344930527476711424000000000000000000000 ≤ (-1926225438698432845726075420495689292342778485262844394695402328439702643256491762385558556087474054276328042370086548416802497685195427480245484788883775657947266839 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-1926225438698432845726075420495689292342778485262844394695402328439702643256491762385558556087474054276328042370086548416802497685195427480245484788883775657947266839 : Int) * 1099511627776 < ((-1726522113026 : Int)+1) * 1226689917023465666298783672846559864394235045410996975198913593509367332536710593087108740190772219656995305191981402298921306344930527476711424000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F00LogY) * q11EdgeS005G035082F00LogP6) / ((1 : Rat) - (q11EdgeS005G035082F00LogY ^ 2))))) + ((q11EdgeS005G035082F00LogK : Rat) * L2.hi))) = N3.frac (-1726522113026) 1099511627776 := root129_rdn_cert (-1726522113026 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1226689917023465666298783672846559864394235045410996975198913593509367332536710593087108740190772219656995305191981402298921306344930527476711424000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1726522113024 : Int)-1) * 1226689917023465666298783672846559864394235045410996975198913593509367332536710593087108740190772219656995305191981402298921306344930527476711424000000000000000000000 < (-1926225438696930831277425997468659031157467538207813384178903837968928750266151211744546349066107707205216139109185025524727533288987629122860394626700606410200875241 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-1926225438696930831277425997468659031157467538207813384178903837968928750266151211744546349066107707205216139109185025524727533288987629122860394626700606410200875241 : Int) * 1099511627776 ≤ (-1726522113024 : Int) * 1226689917023465666298783672846559864394235045410996975198913593509367332536710593087108740190772219656995305191981402298921306344930527476711424000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F00LogY) * q11EdgeS005G035082F00LogP6) / ((1 : Rat) - (q11EdgeS005G035082F00LogY ^ 2))))) + ((q11EdgeS005G035082F00LogUp - q11EdgeS005G035082F00LogDown) / q11EdgeS005G035082F00LogDown)) + ((q11EdgeS005G035082F00LogK : Rat) * L2.lo))) = N3.frac (-1726522113024) 1099511627776 := root129_rup_cert (-1726522113024 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G035082F00LogPositive.lo = N3.frac (-863261056513) (549755813888) := by simp only [q11EdgeS005G035082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G035082F00LogPositive.hi = N3.frac (-1686056751) (1073741824) := by simp only [q11EdgeS005G035082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1726522113026 : Int) * 549755813888 = (-863261056513 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G035082F00LogY) * q11EdgeS005G035082F00LogP6) / ((1 : Rat) - (q11EdgeS005G035082F00LogY ^ 2))))) + ((q11EdgeS005G035082F00LogK : Rat) * L2.hi))) = q11EdgeS005G035082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1073741824 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1726522113024 : Int) * 1073741824 = (-1686056751 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G035082F00LogY * q11EdgeS005G035082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G035082F00LogY) * q11EdgeS005G035082F00LogP6) / ((1 : Rat) - (q11EdgeS005G035082F00LogY ^ 2))))) + ((q11EdgeS005G035082F00LogUp - q11EdgeS005G035082F00LogDown) / q11EdgeS005G035082F00LogDown)) + ((q11EdgeS005G035082F00LogK : Rat) * L2.lo))) = q11EdgeS005G035082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G035082F00LogValue : QI := ⟨((-863261056513 : Rat) / 549755813888), ((-1686056751 : Rat) / 1073741824)⟩
theorem q11EdgeS005G035082F00LogValue_exact : logI q11EdgeS005G035082F00LogArgument = q11EdgeS005G035082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082F00LogArgument q11EdgeS005G035082F00LogK q11EdgeS005G035082F00LogPositive q11EdgeS005G035082F00LogValue q11EdgeS005G035082F00LogK_exact q11EdgeS005G035082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F00LogArgument = N3.frac (13761545036159662799438654558227292586361) (66164285611861082016257581382184025000000) := by simp only [q11EdgeS005G035082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (66164285611861082016257581382184025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 66164285611861082016257581382184025000000 < (13761545036159662799438654558227292586361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082F00LogPositive.lo = N3.frac (-863261056513) (549755813888) := by simp only [q11EdgeS005G035082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082F00LogPositive.hi = N3.frac (-1686056751) (1073741824) := by simp only [q11EdgeS005G035082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082F00LogValue.lo = N3.frac (-863261056513) (549755813888) := by simp only [q11EdgeS005G035082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082F00LogValue.hi = N3.frac (-1686056751) (1073741824) := by simp only [q11EdgeS005G035082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-863261056513 : Int) * 549755813888 = (-863261056513 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082F00LogPositive.lo = q11EdgeS005G035082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1073741824 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1073741824 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1686056751 : Int) * 1073741824 = (-1686056751 : Int) * 1073741824 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082F00LogPositive.hi = q11EdgeS005G035082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082F00AtanMagnitude : Rat := ((97966397811597553269 : Rat) / 64530070013750000000)
def q11EdgeS005G035082F00AtanReduced : Rat := ((64530070013750000000 : Rat) / 97966397811597553269)
def q11EdgeS005G035082F00AtanRatio : Rat := ((-35778913379792659807 : Rat) / 585455801287640213076)
def q11EdgeS005G035082F00AtanDown : Rat := ((-67194365833 : Rat) / 1099511627776)
def q11EdgeS005G035082F00AtanUp : Rat := ((-8399295729 : Rat) / 137438953472)
def q11EdgeS005G035082F00AtanIndex : Nat := 3
theorem q11EdgeS005G035082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082F00AtanArgument = q11EdgeS005G035082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082F00AtanArgument = N3.frac (97966397811597553269) (64530070013750000000) := by simp only [q11EdgeS005G035082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 64530070013750000000 ≤ (97966397811597553269 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G035082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G035082F00AtanMagnitude = N3.frac (97966397811597553269) (64530070013750000000) := by simp only [q11EdgeS005G035082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (97966397811597553269 : Int) * 64530070013750000000 = (97966397811597553269 : Int) * 64530070013750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082F00AtanArgument = q11EdgeS005G035082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G035082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082F00AtanMagnitude = q11EdgeS005G035082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G035082F00AtanMagnitude = N3.frac (97966397811597553269) (64530070013750000000) := by simp only [q11EdgeS005G035082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 64530070013750000000 < (97966397811597553269 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (64530070013750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (97966397811597553269 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (97966397811597553269 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 64530070013750000000 * (97966397811597553269 : Int) = (64530070013750000000 : Int) * 1 * (97966397811597553269 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082F00AtanMagnitude) = N3.frac (64530070013750000000) (97966397811597553269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082F00AtanReduced = N3.frac (64530070013750000000) (97966397811597553269) := by simp only [q11EdgeS005G035082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (97966397811597553269 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (97966397811597553269 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (64530070013750000000 : Int) * 97966397811597553269 = (64530070013750000000 : Int) * 97966397811597553269 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082F00AtanMagnitude) = q11EdgeS005G035082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082F00AtanIndex_exact : atIdx q11EdgeS005G035082F00AtanReduced = q11EdgeS005G035082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G035082F00AtanReduced = N3.frac (64530070013750000000) (97966397811597553269) := by simp only [q11EdgeS005G035082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (97966397811597553269 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 97966397811597553269 ≤ (64530070013750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (97966397811597553269 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 97966397811597553269 ≤ (64530070013750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (97966397811597553269 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 97966397811597553269 ≤ (64530070013750000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G035082F00AtanIndex]
theorem q11EdgeS005G035082F00AtanRatio_exact : (q11EdgeS005G035082F00AtanReduced - (q11EdgeS005G035082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082F00AtanReduced * ((q11EdgeS005G035082F00AtanIndex : Rat) / 4)) = q11EdgeS005G035082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G035082F00AtanReduced = N3.frac (64530070013750000000) (97966397811597553269) := by simp only [q11EdgeS005G035082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G035082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G035082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G035082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (97966397811597553269 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (391865591246390213076 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((64530070013750000000 : Int) * 4 - (3 : Int) * 97966397811597553269) * (391865591246390213076 : Int) = (-35778913379792659807 : Int) * 97966397811597553269 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082F00AtanReduced - ((q11EdgeS005G035082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-35778913379792659807) (391865591246390213076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (97966397811597553269 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32655465937199184423 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (64530070013750000000 : Int) * (3 : Int) * (32655465937199184423 : Int) = (16132517503437500000 : Int) * 97966397811597553269 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082F00AtanReduced * ((q11EdgeS005G035082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (16132517503437500000) (32655465937199184423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (32655465937199184423 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32655465937199184423 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 32655465937199184423 + (16132517503437500000 : Int) * 1) * (32655465937199184423 : Int) = (48787983440636684423 : Int) * 1 * 32655465937199184423 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082F00AtanReduced * ((q11EdgeS005G035082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (48787983440636684423) (32655465937199184423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (391865591246390213076 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (32655465937199184423 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (585455801287640213076 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48787983440636684423 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-35778913379792659807 : Int) * 32655465937199184423 * (585455801287640213076 : Int) = (-35778913379792659807 : Int) * 391865591246390213076 * (48787983440636684423 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082F00AtanReduced - ((q11EdgeS005G035082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082F00AtanReduced * ((q11EdgeS005G035082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-35778913379792659807) (585455801287640213076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082F00AtanRatio = N3.frac (-35778913379792659807) (585455801287640213076) := by simp only [q11EdgeS005G035082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (585455801287640213076 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (585455801287640213076 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-35778913379792659807 : Int) * 585455801287640213076 = (-35778913379792659807 : Int) * 585455801287640213076 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082F00AtanReduced - ((q11EdgeS005G035082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082F00AtanReduced * ((q11EdgeS005G035082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082F00AtanDown_exact : rdn q11EdgeS005G035082F00AtanRatio = q11EdgeS005G035082F00AtanDown := by
  have hBridge1 : q11EdgeS005G035082F00AtanRatio = N3.frac (-35778913379792659807) (585455801287640213076) := by simp only [q11EdgeS005G035082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (585455801287640213076 : Nat) := by decide +kernel
  have hInt3 : (-67194365833 : Int) * 585455801287640213076 ≤ (-35778913379792659807 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-35778913379792659807 : Int) * 1099511627776 < ((-67194365833 : Int)+1) * 585455801287640213076 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082F00AtanRatio) = N3.frac (-67194365833) 1099511627776 := root129_rdn_cert (-67194365833 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-67194365833 : Int) * 1099511627776 = (-67194365833 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082F00AtanRatio) = q11EdgeS005G035082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082F00AtanUp_exact : rup q11EdgeS005G035082F00AtanRatio = q11EdgeS005G035082F00AtanUp := by
  have hBridge1 : q11EdgeS005G035082F00AtanRatio = N3.frac (-35778913379792659807) (585455801287640213076) := by simp only [q11EdgeS005G035082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (585455801287640213076 : Nat) := by decide +kernel
  have hInt3 : ((-67194365832 : Int)-1) * 585455801287640213076 < (-35778913379792659807 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-35778913379792659807 : Int) * 1099511627776 ≤ (-67194365832 : Int) * 585455801287640213076 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082F00AtanRatio) = N3.frac (-67194365832) 1099511627776 := root129_rup_cert (-67194365832 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082F00AtanUp = N3.frac (-8399295729) (137438953472) := by simp only [q11EdgeS005G035082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-67194365832 : Int) * 137438953472 = (-8399295729 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082F00AtanRatio) = q11EdgeS005G035082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082F00AtanH0 : Rat := ((1276625959914742711734516102496382571891215926973315654680191002344368183303603817941885454939963731030883006118832907501699 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G035082F00AtanH1 : Rat := ((351650193077937256558946089312669501239392204065961472478814265118583932161824874224360677267079789 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G035082F00AtanH2 : Rat := ((174452581260616233149693639478954966095494303853896853671752415509762852259 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G035082F00AtanH3 : Rat := ((144269649598621177918309007265121529232076560425119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G035082F00AtanH4 : Rat := ((13257548270563629581712935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G035082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082F00AtanP1 : Rat := ((4515082799699037783889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G035082F00AtanP2 : Rat := ((20385972688138101349265260273926444267964321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G035082F00AtanP3 : Rat := ((92044354639346697908924006435837785025818183182485924829160624369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G035082F00AtanP4 : Rat := ((415587882441512606012614161605620668139750668502211608676675358867083212613925328991041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G035082F00AtanP5 : Rat := ((1876413699775019323302255404853459080745086353365873543252968343152592367361533715452858217122981544975138449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G035082F00AtanP6 : Rat := ((8472163220973823990884322142001995246646726028451879664133476469535970408851210149145543334032103563460265106295104915989916648161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G035082F00AtanH6_exact : hsum (-q11EdgeS005G035082F00AtanDown ^ 2) 6 0 = q11EdgeS005G035082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge8 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (-4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082F00AtanH5_exact : hsum (-q11EdgeS005G035082F00AtanDown ^ 2) 5 1 = q11EdgeS005G035082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge8 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (-4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4515082799699037783889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH6)) = q11EdgeS005G035082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F00AtanDown ^ 2) 5 0 q11EdgeS005G035082F00AtanH6 q11EdgeS005G035082F00AtanH5 q11EdgeS005G035082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9e7ec0803cc835c8 : q11EdgeS005G035082F00AtanH4 = N3.frac (13257548270563629581712935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanH4_exact : hsum (-q11EdgeS005G035082F00AtanDown ^ 2) 4 2 = q11EdgeS005G035082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge8 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (-4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F00AtanH4 = N3.frac (13257548270563629581712935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e7ec0803cc835c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4515082799699037783889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4515082799699037783889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH5) = N3.frac (-4515082799699037783889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4515082799699037783889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257548270563629581712935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH5)) = N3.frac (13257548270563629581712935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257548270563629581712935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257548270563629581712935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH5)) = q11EdgeS005G035082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F00AtanDown ^ 2) 4 1 q11EdgeS005G035082F00AtanH5 q11EdgeS005G035082F00AtanH4 q11EdgeS005G035082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a20925fd3844c83f : q11EdgeS005G035082F00AtanH3 = N3.frac (144269649598621177918309007265121529232076560425119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanH3_exact : hsum (-q11EdgeS005G035082F00AtanDown ^ 2) 3 3 = q11EdgeS005G035082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge8 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (-4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F00AtanH3 = N3.frac (144269649598621177918309007265121529232076560425119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a20925fd3844c83f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F00AtanH4 = N3.frac (13257548270563629581712935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e7ec0803cc835c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4515082799699037783889 : Int) * (13257548270563629581712935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-59858928162601569122255881970069959122965904215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH4) = N3.frac (-59858928162601569122255881970069959122965904215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-59858928162601569122255881970069959122965904215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144269649598621177918309007265121529232076560425119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH4)) = N3.frac (144269649598621177918309007265121529232076560425119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144269649598621177918309007265121529232076560425119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144269649598621177918309007265121529232076560425119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH4)) = q11EdgeS005G035082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F00AtanDown ^ 2) 3 2 q11EdgeS005G035082F00AtanH4 q11EdgeS005G035082F00AtanH3 q11EdgeS005G035082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f91b5686a45cb6ac : q11EdgeS005G035082F00AtanH2 = N3.frac (174452581260616233149693639478954966095494303853896853671752415509762852259) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanH2_exact : hsum (-q11EdgeS005G035082F00AtanDown ^ 2) 2 4 = q11EdgeS005G035082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge8 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (-4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F00AtanH2 = N3.frac (174452581260616233149693639478954966095494303853896853671752415509762852259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f91b5686a45cb6ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F00AtanH3 = N3.frac (144269649598621177918309007265121529232076560425119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a20925fd3844c83f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4515082799699037783889 : Int) * (144269649598621177918309007265121529232076560425119 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-93055630488763095810562618918793394285320387357884636457319683641301113 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH3) = N3.frac (-93055630488763095810562618918793394285320387357884636457319683641301113) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-93055630488763095810562618918793394285320387357884636457319683641301113 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174452581260616233149693639478954966095494303853896853671752415509762852259 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH3)) = N3.frac (174452581260616233149693639478954966095494303853896853671752415509762852259) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174452581260616233149693639478954966095494303853896853671752415509762852259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174452581260616233149693639478954966095494303853896853671752415509762852259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH3)) = q11EdgeS005G035082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F00AtanDown ^ 2) 2 3 q11EdgeS005G035082F00AtanH3 q11EdgeS005G035082F00AtanH2 q11EdgeS005G035082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_27604cbb270bf2fc : q11EdgeS005G035082F00AtanH1 = N3.frac (351650193077937256558946089312669501239392204065961472478814265118583932161824874224360677267079789) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanH1_exact : hsum (-q11EdgeS005G035082F00AtanDown ^ 2) 1 5 = q11EdgeS005G035082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge8 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (-4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F00AtanH1 = N3.frac (351650193077937256558946089312669501239392204065961472478814265118583932161824874224360677267079789) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27604cbb270bf2fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F00AtanH2 = N3.frac (174452581260616233149693639478954966095494303853896853671752415509762852259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f91b5686a45cb6ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4515082799699037783889 : Int) * (174452581260616233149693639478954966095494303853896853671752415509762852259 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-787667849012907036232492205306597670054042122886234562447600172082322591980816529428067077455251 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH2) = N3.frac (-787667849012907036232492205306597670054042122886234562447600172082322591980816529428067077455251) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-787667849012907036232492205306597670054042122886234562447600172082322591980816529428067077455251 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351650193077937256558946089312669501239392204065961472478814265118583932161824874224360677267079789 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH2)) = N3.frac (351650193077937256558946089312669501239392204065961472478814265118583932161824874224360677267079789) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351650193077937256558946089312669501239392204065961472478814265118583932161824874224360677267079789 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351650193077937256558946089312669501239392204065961472478814265118583932161824874224360677267079789 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH2)) = q11EdgeS005G035082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F00AtanDown ^ 2) 1 4 q11EdgeS005G035082F00AtanH2 q11EdgeS005G035082F00AtanH1 q11EdgeS005G035082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7ea9fcd5f0ce4f77 : q11EdgeS005G035082F00AtanH0 = N3.frac (1276625959914742711734516102496382571891215926973315654680191002344368183303603817941885454939963731030883006118832907501699) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanH0_exact : hsum (-q11EdgeS005G035082F00AtanDown ^ 2) 0 6 = q11EdgeS005G035082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge8 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (-4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082F00AtanH0 = N3.frac (1276625959914742711734516102496382571891215926973315654680191002344368183303603817941885454939963731030883006118832907501699) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ea9fcd5f0ce4f77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082F00AtanH1 = N3.frac (351650193077937256558946089312669501239392204065961472478814265118583932161824874224360677267079789) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27604cbb270bf2fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4515082799699037783889 : Int) * (351650193077937256558946089312669501239392204065961472478814265118583932161824874224360677267079789 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1587729738277040145163887645108305901988440477149984170985379143252389594732573399788994933704495529889064007677101719421 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH1) = N3.frac (-1587729738277040145163887645108305901988440477149984170985379143252389594732573399788994933704495529889064007677101719421) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1587729738277040145163887645108305901988440477149984170985379143252389594732573399788994933704495529889064007677101719421 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276625959914742711734516102496382571891215926973315654680191002344368183303603817941885454939963731030883006118832907501699 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH1)) = N3.frac (1276625959914742711734516102496382571891215926973315654680191002344368183303603817941885454939963731030883006118832907501699) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276625959914742711734516102496382571891215926973315654680191002344368183303603817941885454939963731030883006118832907501699 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276625959914742711734516102496382571891215926973315654680191002344368183303603817941885454939963731030883006118832907501699 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082F00AtanDown ^ 2)) * q11EdgeS005G035082F00AtanH1)) = q11EdgeS005G035082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082F00AtanDown ^ 2) 0 5 q11EdgeS005G035082F00AtanH1 q11EdgeS005G035082F00AtanH0 q11EdgeS005G035082F00AtanH1_exact hBridge33
theorem q11EdgeS005G035082F00AtanP0_exact : (q11EdgeS005G035082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G035082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c338347a72040147 : q11EdgeS005G035082F00AtanP1 = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanP1_exact : (q11EdgeS005G035082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G035082F00AtanP1 = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c338347a72040147
  have hBridge2 : q11EdgeS005G035082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge10 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4515082799699037783889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F00AtanP0 * (q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4515082799699037783889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4515082799699037783889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F00AtanP0 * (q11EdgeS005G035082F00AtanDown ^ 2)) = q11EdgeS005G035082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F00AtanDown ^ 2) 0 q11EdgeS005G035082F00AtanP0 q11EdgeS005G035082F00AtanP1 q11EdgeS005G035082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6481094c3d30463b : q11EdgeS005G035082F00AtanP2 = N3.frac (20385972688138101349265260273926444267964321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanP2_exact : (q11EdgeS005G035082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G035082F00AtanP2 = N3.frac (20385972688138101349265260273926444267964321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6481094c3d30463b
  have hBridge2 : q11EdgeS005G035082F00AtanP1 = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c338347a72040147
  have hBridge3 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge10 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4515082799699037783889 : Int) * (4515082799699037783889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20385972688138101349265260273926444267964321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F00AtanP1 * (q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (20385972688138101349265260273926444267964321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20385972688138101349265260273926444267964321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20385972688138101349265260273926444267964321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F00AtanP1 * (q11EdgeS005G035082F00AtanDown ^ 2)) = q11EdgeS005G035082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F00AtanDown ^ 2) 1 q11EdgeS005G035082F00AtanP1 q11EdgeS005G035082F00AtanP2 q11EdgeS005G035082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a521cd73807d7268 : q11EdgeS005G035082F00AtanP3 = N3.frac (92044354639346697908924006435837785025818183182485924829160624369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanP3_exact : (q11EdgeS005G035082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G035082F00AtanP3 = N3.frac (92044354639346697908924006435837785025818183182485924829160624369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a521cd73807d7268
  have hBridge2 : q11EdgeS005G035082F00AtanP2 = N3.frac (20385972688138101349265260273926444267964321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6481094c3d30463b
  have hBridge3 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge10 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20385972688138101349265260273926444267964321 : Int) * (4515082799699037783889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (92044354639346697908924006435837785025818183182485924829160624369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F00AtanP2 * (q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (92044354639346697908924006435837785025818183182485924829160624369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92044354639346697908924006435837785025818183182485924829160624369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (92044354639346697908924006435837785025818183182485924829160624369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F00AtanP2 * (q11EdgeS005G035082F00AtanDown ^ 2)) = q11EdgeS005G035082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F00AtanDown ^ 2) 2 q11EdgeS005G035082F00AtanP2 q11EdgeS005G035082F00AtanP3 q11EdgeS005G035082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d08896b3e051287b : q11EdgeS005G035082F00AtanP4 = N3.frac (415587882441512606012614161605620668139750668502211608676675358867083212613925328991041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanP4_exact : (q11EdgeS005G035082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G035082F00AtanP4 = N3.frac (415587882441512606012614161605620668139750668502211608676675358867083212613925328991041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d08896b3e051287b
  have hBridge2 : q11EdgeS005G035082F00AtanP3 = N3.frac (92044354639346697908924006435837785025818183182485924829160624369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a521cd73807d7268
  have hBridge3 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge10 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92044354639346697908924006435837785025818183182485924829160624369 : Int) * (4515082799699037783889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (415587882441512606012614161605620668139750668502211608676675358867083212613925328991041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F00AtanP3 * (q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (415587882441512606012614161605620668139750668502211608676675358867083212613925328991041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (415587882441512606012614161605620668139750668502211608676675358867083212613925328991041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (415587882441512606012614161605620668139750668502211608676675358867083212613925328991041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F00AtanP3 * (q11EdgeS005G035082F00AtanDown ^ 2)) = q11EdgeS005G035082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F00AtanDown ^ 2) 3 q11EdgeS005G035082F00AtanP3 q11EdgeS005G035082F00AtanP4 q11EdgeS005G035082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_096fe62e0aa0843b : q11EdgeS005G035082F00AtanP5 = N3.frac (1876413699775019323302255404853459080745086353365873543252968343152592367361533715452858217122981544975138449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanP5_exact : (q11EdgeS005G035082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G035082F00AtanP5 = N3.frac (1876413699775019323302255404853459080745086353365873543252968343152592367361533715452858217122981544975138449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_096fe62e0aa0843b
  have hBridge2 : q11EdgeS005G035082F00AtanP4 = N3.frac (415587882441512606012614161605620668139750668502211608676675358867083212613925328991041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d08896b3e051287b
  have hBridge3 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge10 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (415587882441512606012614161605620668139750668502211608676675358867083212613925328991041 : Int) * (4515082799699037783889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1876413699775019323302255404853459080745086353365873543252968343152592367361533715452858217122981544975138449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F00AtanP4 * (q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (1876413699775019323302255404853459080745086353365873543252968343152592367361533715452858217122981544975138449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1876413699775019323302255404853459080745086353365873543252968343152592367361533715452858217122981544975138449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1876413699775019323302255404853459080745086353365873543252968343152592367361533715452858217122981544975138449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F00AtanP4 * (q11EdgeS005G035082F00AtanDown ^ 2)) = q11EdgeS005G035082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F00AtanDown ^ 2) 4 q11EdgeS005G035082F00AtanP4 q11EdgeS005G035082F00AtanP5 q11EdgeS005G035082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_20fea9685c5bfeea : q11EdgeS005G035082F00AtanP6 = N3.frac (8472163220973823990884322142001995246646726028451879664133476469535970408851210149145543334032103563460265106295104915989916648161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanP6_exact : (q11EdgeS005G035082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G035082F00AtanP6 = N3.frac (8472163220973823990884322142001995246646726028451879664133476469535970408851210149145543334032103563460265106295104915989916648161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_20fea9685c5bfeea
  have hBridge2 : q11EdgeS005G035082F00AtanP5 = N3.frac (1876413699775019323302255404853459080745086353365873543252968343152592367361533715452858217122981544975138449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_096fe62e0aa0843b
  have hBridge3 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67194365833 : Int) * (-67194365833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4515082799699037783889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082F00AtanDown ^ 2) = (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanDown) := pow_two q11EdgeS005G035082F00AtanDown
  have hBridge10 : (q11EdgeS005G035082F00AtanDown ^ 2) = N3.frac (4515082799699037783889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1876413699775019323302255404853459080745086353365873543252968343152592367361533715452858217122981544975138449 : Int) * (4515082799699037783889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8472163220973823990884322142001995246646726028451879664133476469535970408851210149145543334032103563460265106295104915989916648161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082F00AtanP5 * (q11EdgeS005G035082F00AtanDown ^ 2)) = N3.frac (8472163220973823990884322142001995246646726028451879664133476469535970408851210149145543334032103563460265106295104915989916648161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8472163220973823990884322142001995246646726028451879664133476469535970408851210149145543334032103563460265106295104915989916648161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8472163220973823990884322142001995246646726028451879664133476469535970408851210149145543334032103563460265106295104915989916648161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082F00AtanP5 * (q11EdgeS005G035082F00AtanDown ^ 2)) = q11EdgeS005G035082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082F00AtanDown ^ 2) 5 q11EdgeS005G035082F00AtanP5 q11EdgeS005G035082F00AtanP6 q11EdgeS005G035082F00AtanP5_exact hBridge19
def q11EdgeS005G035082F00AtanSeries : QI := ⟨((-1348154098691377337236107745034065972787683684634842157869963607734695232094480608634305198223168329911800769870238684258223800896161955047060482868328257677831 : Rat) / (6435 * 2 ^ 520)), ((-1348154098671288321726005816692405111785097457492148745905811003535335456664084373758697355497006093954937362013216246361392486835497875001805573002075404113401 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G035082F00AtanShifted : QI := ⟨((1226918023696555000977280383878901887375337479196850753351286538153131522116894957496662306973565107545340457612815058206503843923366242938532384708992095475200635503194823337 : Rat) / (613689422607421875 * 2 ^ 520)), ((1226918023698470838792773911750332389099632188685122256288671812303748250001676119859289081562983918800277414352321843401613284244579599882234066786651887599557568804741555543 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G035082F00AtanPositive : QI := ⟨((2081849544653028722631935892230438819033143927590867251981011377220911343453281259084797482394142845697819275075942884371276603678239270890209329210293104420940276871279303337 : Rat) / (613689422607421875 * 2 ^ 520)), ((2081849544654944560457961554382775157224206074928681555190653697154671632298224911424273567473493697333093153337508266192019021905633052362383167810889282797446294710344852823 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G035082F00AtanValue : QI := ⟨((543341387551 : Rat) / 549755813888), ((16979418361 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_64197ea631ada417 : q11EdgeS005G035082F00AtanSeries.lo = N3.frac (-1348154098691377337236107745034065972787683684634842157869963607734695232094480608634305198223168329911800769870238684258223800896161955047060482868328257677831) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4580f558d40e4d76 : q11EdgeS005G035082F00AtanSeries.hi = N3.frac (-1348154098671288321726005816692405111785097457492148745905811003535335456664084373758697355497006093954937362013216246361392486835497875001805573002075404113401) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanSeries_exact : atser q11EdgeS005G035082F00AtanRatio = q11EdgeS005G035082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082F00AtanRatio q11EdgeS005G035082F00AtanDown q11EdgeS005G035082F00AtanUp q11EdgeS005G035082F00AtanH0 q11EdgeS005G035082F00AtanP6 q11EdgeS005G035082F00AtanSeries
    q11EdgeS005G035082F00AtanDown_exact q11EdgeS005G035082F00AtanUp_exact q11EdgeS005G035082F00AtanH0_exact q11EdgeS005G035082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F00AtanDown = N3.frac (-67194365833) (1099511627776) := by simp only [q11EdgeS005G035082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082F00AtanUp = N3.frac (-8399295729) (137438953472) := by simp only [q11EdgeS005G035082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082F00AtanH0 = N3.frac (1276625959914742711734516102496382571891215926973315654680191002344368183303603817941885454939963731030883006118832907501699) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ea9fcd5f0ce4f77
  have hBridge7 : q11EdgeS005G035082F00AtanP6 = N3.frac (8472163220973823990884322142001995246646726028451879664133476469535970408851210149145543334032103563460265106295104915989916648161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_20fea9685c5bfeea
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-67194365833 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G035082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-67194365833 : Int) * (1276625959914742711734516102496382571891215926973315654680191002344368183303603817941885454939963731030883006118832907501699 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-85782071782416015262359536964371255094783785676241184529566652829842436356147957450082580393017559994640766934171635857668212675050267 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanH0) = N3.frac (-85782071782416015262359536964371255094783785676241184529566652829842436356147957450082580393017559994640766934171635857668212675050267) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G035082F00AtanDown) = N3.frac (67194365833) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-67194365833) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (67194365833 : Int) * (8472163220973823990884322142001995246646726028451879664133476469535970408851210149145543334032103563460265106295104915989916648161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (569281634867002747760433199193904243619107175267518768788277986836097275405010796026448131148507685809691984911557910982143190595707380683113 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G035082F00AtanDown) * q11EdgeS005G035082F00AtanP6) = N3.frac (569281634867002747760433199193904243619107175267518768788277986836097275405010796026448131148507685809691984911557910982143190595707380683113) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (569281634867002747760433199193904243619107175267518768788277986836097275405010796026448131148507685809691984911557910982143190595707380683113 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (569281634867002747760433199193904243619107175267518768788277986836097275405010796026448131148507685809691984911557910982143190595707380683113 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G035082F00AtanDown) * q11EdgeS005G035082F00AtanP6) / (13 : Rat)) = N3.frac (569281634867002747760433199193904243619107175267518768788277986836097275405010796026448131148507685809691984911557910982143190595707380683113) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-85782071782416015262359536964371255094783785676241184529566652829842436356147957450082580393017559994640766934171635857668212675050267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (569281634867002747760433199193904243619107175267518768788277986836097275405010796026448131148507685809691984911557910982143190595707380683113 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1348154098691377337236107745034065972787683684634842157869963607734695232094480608634305198223168329911800769870238684258223800896161955047060482868328257677831 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanH0) - (((-q11EdgeS005G035082F00AtanDown) * q11EdgeS005G035082F00AtanP6) / (13 : Rat))) = N3.frac (-1348154098691377337236107745034065972787683684634842157869963607734695232094480608634305198223168329911800769870238684258223800896161955047060482868328257677831) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-85782071782416015262359536964371255094783785676241184529566652829842436356147957450082580393017559994640766934171635857668212675050267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (569281634867002747760433199193904243619107175267518768788277986836097275405010796026448131148507685809691984911557910982143190595707380683113 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1348154098691376773647289226701345689958816482669640974953860092891114131699273640898002547262480263728150932847629732663158738453830082725301793118021381395961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanH0) + (((-q11EdgeS005G035082F00AtanDown) * q11EdgeS005G035082F00AtanP6) / (13 : Rat))) = N3.frac (-1348154098691376773647289226701345689958816482669640974953860092891114131699273640898002547262480263728150932847629732663158738453830082725301793118021381395961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-8399295729 : Int) * 1099511627776 - (-67194365833 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G035082F00AtanUp - q11EdgeS005G035082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1348154098691376773647289226701345689958816482669640974953860092891114131699273640898002547262480263728150932847629732663158738453830082725301793118021381395961 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1348154098671288321726005816692405111785097457492148745905811003535335456664084373758697355497006093954937362013216246361392486835497875001805573002075404113401 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanH0) + (((-q11EdgeS005G035082F00AtanDown) * q11EdgeS005G035082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G035082F00AtanUp - q11EdgeS005G035082F00AtanDown)) = N3.frac (-1348154098671288321726005816692405111785097457492148745905811003535335456664084373758697355497006093954937362013216246361392486835497875001805573002075404113401) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G035082F00AtanSeries.lo = N3.frac (-1348154098691377337236107745034065972787683684634842157869963607734695232094480608634305198223168329911800769870238684258223800896161955047060482868328257677831) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64197ea631ada417
  have hBridge53 : q11EdgeS005G035082F00AtanSeries.hi = N3.frac (-1348154098671288321726005816692405111785097457492148745905811003535335456664084373758697355497006093954937362013216246361392486835497875001805573002075404113401) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4580f558d40e4d76
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1348154098691377337236107745034065972787683684634842157869963607734695232094480608634305198223168329911800769870238684258223800896161955047060482868328257677831 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1348154098691377337236107745034065972787683684634842157869963607734695232094480608634305198223168329911800769870238684258223800896161955047060482868328257677831 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanH0) - (((-q11EdgeS005G035082F00AtanDown) * q11EdgeS005G035082F00AtanP6) / (13 : Rat))) = q11EdgeS005G035082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1348154098671288321726005816692405111785097457492148745905811003535335456664084373758697355497006093954937362013216246361392486835497875001805573002075404113401 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1348154098671288321726005816692405111785097457492148745905811003535335456664084373758697355497006093954937362013216246361392486835497875001805573002075404113401 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G035082F00AtanDown * q11EdgeS005G035082F00AtanH0) + (((-q11EdgeS005G035082F00AtanDown) * q11EdgeS005G035082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G035082F00AtanUp - q11EdgeS005G035082F00AtanDown)) = q11EdgeS005G035082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6e3c7423a8010c94 : q11EdgeS005G035082F00AtanShifted.lo = N3.frac (1226918023696555000977280383878901887375337479196850753351286538153131522116894957496662306973565107545340457612815058206503843923366242938532384708992095475200635503194823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f6a273084e4694d : q11EdgeS005G035082F00AtanShifted.hi = N3.frac (1226918023698470838792773911750332389099632188685122256288671812303748250001676119859289081562983918800277414352321843401613284244579599882234066786651887599557568804741555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanShifted_exact : atanS q11EdgeS005G035082F00AtanReduced = q11EdgeS005G035082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082F00AtanReduced q11EdgeS005G035082F00AtanRatio q11EdgeS005G035082F00AtanIndex q11EdgeS005G035082F00AtanSeries q11EdgeS005G035082F00AtanShifted
    q11EdgeS005G035082F00AtanIndex_exact q11EdgeS005G035082F00AtanRatio_exact q11EdgeS005G035082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082F00AtanSeries.lo = N3.frac (-1348154098691377337236107745034065972787683684634842157869963607734695232094480608634305198223168329911800769870238684258223800896161955047060482868328257677831) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64197ea631ada417
  have hBridge9 : q11EdgeS005G035082F00AtanSeries.hi = N3.frac (-1348154098671288321726005816692405111785097457492148745905811003535335456664084373758697355497006093954937362013216246361392486835497875001805573002075404113401) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4580f558d40e4d76
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1348154098691377337236107745034065972787683684634842157869963607734695232094480608634305198223168329911800769870238684258223800896161955047060482868328257677831 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1226918023696555000977280383878901887375337479196850753351286538153131522116894957496662306973565107545340457612815058206503843923366242938532384708992095475200635503194823337 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G035082F00AtanSeries.lo) = N3.frac (1226918023696555000977280383878901887375337479196850753351286538153131522116894957496662306973565107545340457612815058206503843923366242938532384708992095475200635503194823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1348154098671288321726005816692405111785097457492148745905811003535335456664084373758697355497006093954937362013216246361392486835497875001805573002075404113401 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1226918023698470838792773911750332389099632188685122256288671812303748250001676119859289081562983918800277414352321843401613284244579599882234066786651887599557568804741555543 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G035082F00AtanSeries.hi) = N3.frac (1226918023698470838792773911750332389099632188685122256288671812303748250001676119859289081562983918800277414352321843401613284244579599882234066786651887599557568804741555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G035082F00AtanShifted.lo = N3.frac (1226918023696555000977280383878901887375337479196850753351286538153131522116894957496662306973565107545340457612815058206503843923366242938532384708992095475200635503194823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e3c7423a8010c94
  have hBridge21 : q11EdgeS005G035082F00AtanShifted.hi = N3.frac (1226918023698470838792773911750332389099632188685122256288671812303748250001676119859289081562983918800277414352321843401613284244579599882234066786651887599557568804741555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f6a273084e4694d
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1226918023696555000977280383878901887375337479196850753351286538153131522116894957496662306973565107545340457612815058206503843923366242938532384708992095475200635503194823337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1226918023696555000977280383878901887375337479196850753351286538153131522116894957496662306973565107545340457612815058206503843923366242938532384708992095475200635503194823337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G035082F00AtanSeries.lo) = q11EdgeS005G035082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1226918023698470838792773911750332389099632188685122256288671812303748250001676119859289081562983918800277414352321843401613284244579599882234066786651887599557568804741555543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1226918023698470838792773911750332389099632188685122256288671812303748250001676119859289081562983918800277414352321843401613284244579599882234066786651887599557568804741555543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G035082F00AtanSeries.hi) = q11EdgeS005G035082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G035082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4bc96c926532d660 : q11EdgeS005G035082F00AtanPositive.lo = N3.frac (2081849544653028722631935892230438819033143927590867251981011377220911343453281259084797482394142845697819275075942884371276603678239270890209329210293104420940276871279303337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13853aedb5c1403a : q11EdgeS005G035082F00AtanPositive.hi = N3.frac (2081849544654944560457961554382775157224206074928681555190653697154671632298224911424273567473493697333093153337508266192019021905633052362383167810889282797446294710344852823) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082F00AtanPositive_exact : atanP q11EdgeS005G035082F00AtanMagnitude = q11EdgeS005G035082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082F00AtanMagnitude q11EdgeS005G035082F00AtanReduced q11EdgeS005G035082F00AtanShifted q11EdgeS005G035082F00AtanPositive
    q11EdgeS005G035082F00AtanReduced_exact q11EdgeS005G035082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F00AtanMagnitude = N3.frac (97966397811597553269) (64530070013750000000) := by simp only [q11EdgeS005G035082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 64530070013750000000 < (97966397811597553269 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082F00AtanShifted.lo = N3.frac (1226918023696555000977280383878901887375337479196850753351286538153131522116894957496662306973565107545340457612815058206503843923366242938532384708992095475200635503194823337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e3c7423a8010c94
  have hBridge24 : q11EdgeS005G035082F00AtanShifted.hi = N3.frac (1226918023698470838792773911750332389099632188685122256288671812303748250001676119859289081562983918800277414352321843401613284244579599882234066786651887599557568804741555543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f6a273084e4694d
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1226918023698470838792773911750332389099632188685122256288671812303748250001676119859289081562983918800277414352321843401613284244579599882234066786651887599557568804741555543 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2081849544653028722631935892230438819033143927590867251981011377220911343453281259084797482394142845697819275075942884371276603678239270890209329210293104420940276871279303337 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082F00AtanShifted.hi) = N3.frac (2081849544653028722631935892230438819033143927590867251981011377220911343453281259084797482394142845697819275075942884371276603678239270890209329210293104420940276871279303337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1226918023696555000977280383878901887375337479196850753351286538153131522116894957496662306973565107545340457612815058206503843923366242938532384708992095475200635503194823337 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2081849544654944560457961554382775157224206074928681555190653697154671632298224911424273567473493697333093153337508266192019021905633052362383167810889282797446294710344852823 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082F00AtanShifted.lo) = N3.frac (2081849544654944560457961554382775157224206074928681555190653697154671632298224911424273567473493697333093153337508266192019021905633052362383167810889282797446294710344852823) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082F00AtanPositive.lo = N3.frac (2081849544653028722631935892230438819033143927590867251981011377220911343453281259084797482394142845697819275075942884371276603678239270890209329210293104420940276871279303337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bc96c926532d660
  have hBridge46 : q11EdgeS005G035082F00AtanPositive.hi = N3.frac (2081849544654944560457961554382775157224206074928681555190653697154671632298224911424273567473493697333093153337508266192019021905633052362383167810889282797446294710344852823) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13853aedb5c1403a
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2081849544653028722631935892230438819033143927590867251981011377220911343453281259084797482394142845697819275075942884371276603678239270890209329210293104420940276871279303337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2081849544653028722631935892230438819033143927590867251981011377220911343453281259084797482394142845697819275075942884371276603678239270890209329210293104420940276871279303337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082F00AtanShifted.hi) = q11EdgeS005G035082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2081849544654944560457961554382775157224206074928681555190653697154671632298224911424273567473493697333093153337508266192019021905633052362383167810889282797446294710344852823 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2081849544654944560457961554382775157224206074928681555190653697154671632298224911424273567473493697333093153337508266192019021905633052362383167810889282797446294710344852823 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082F00AtanShifted.lo) = q11EdgeS005G035082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082F00AtanValue_exact : atanI q11EdgeS005G035082F00AtanArgument = q11EdgeS005G035082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082F00AtanArgument q11EdgeS005G035082F00AtanMagnitude q11EdgeS005G035082F00AtanPositive q11EdgeS005G035082F00AtanValue
    q11EdgeS005G035082F00AtanMagnitude_exact q11EdgeS005G035082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F00AtanArgument = N3.frac (97966397811597553269) (64530070013750000000) := by simp only [q11EdgeS005G035082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64530070013750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 64530070013750000000 ≤ (97966397811597553269 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G035082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082F00AtanPositive.lo = N3.frac (2081849544653028722631935892230438819033143927590867251981011377220911343453281259084797482394142845697819275075942884371276603678239270890209329210293104420940276871279303337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bc96c926532d660
  have hBridge10 : q11EdgeS005G035082F00AtanPositive.hi = N3.frac (2081849544654944560457961554382775157224206074928681555190653697154671632298224911424273567473493697333093153337508266192019021905633052362383167810889282797446294710344852823) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13853aedb5c1403a
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1086682775102 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2081849544653028722631935892230438819033143927590867251981011377220911343453281259084797482394142845697819275075942884371276603678239270890209329210293104420940276871279303337 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1843691538435851470072428853829639780581986886837324633166106851582503806750581214045604081782586068938842071348316352801024426755812809441115980882113211220431235604138688512 rfl
  have hInt13 : (2081849544653028722631935892230438819033143927590867251981011377220911343453281259084797482394142845697819275075942884371276603678239270890209329210293104420940276871279303337 : Int) * 1099511627776 < ((1086682775102 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 262735317745315823281058716078920273869422269791387558866391143787358291235826862021780222629133256187753509887768552893406877831464440988700926621650244779568764395861311487 rfl
  have hBridge14 : (rdn q11EdgeS005G035082F00AtanPositive.lo) = N3.frac (1086682775102) 1099511627776 := root129_rdn_cert (1086682775102 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1086682775104 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2081849544654944560457961554382775157224206074928681555190653697154671632298224911424273567473493697333093153337508266192019021905633052362383167810889282797446294710344852823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1843750648902993066582504169811056639908727210257661010239356540704571759540153986599140784282720090758460553687686353118902302778422487995105084175334424911087553719878811647 rfl
  have hInt17 : (2081849544654944560457961554382775157224206074928681555190653697154671632298224911424273567473493697333093153337508266192019021905633052362383167810889282797446294710344852823 : Int) * 1099511627776 ≤ (1086682775104 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 262676207278174226770983400097503414542681946371051181793141454665290338446254089468243520128999234368135027548398552575529001808854762434711823328429031088912446280121188352 rfl
  have hBridge18 : (rup q11EdgeS005G035082F00AtanPositive.hi) = N3.frac (1086682775104) 1099511627776 := root129_rup_cert (1086682775104 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G035082F00AtanValue.lo = N3.frac (543341387551) (549755813888) := by simp only [q11EdgeS005G035082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G035082F00AtanValue.hi = N3.frac (16979418361) (17179869184) := by simp only [q11EdgeS005G035082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1086682775102 : Int) * 549755813888 = (543341387551 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G035082F00AtanPositive.lo) = q11EdgeS005G035082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1086682775104 : Int) * 17179869184 = (16979418361 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G035082F00AtanPositive.hi) = q11EdgeS005G035082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G035082F00 : EV := ⟨⟨((-237462216291 : Rat) / 549755813888), ((-118731108145 : Rat) / 274877906944)⟩, ⟨((-863261056513 : Rat) / 1099511627776), ((-1686056751 : Rat) / 2147483648)⟩, ⟨((543341387551 : Rat) / 549755813888), ((16979418361 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS005G035082F00AtU_exact : edge q11EdgeS005G035082F00U q11EdgeS005G035082Y = q11EdgeS005G035082F00 := by
  refine q11Edge082_exact q11EdgeS005G035082F00U q11EdgeS005G035082Y q11EdgeS005G035082F00LogArgument q11EdgeS005G035082F00AtanArgument q11EdgeS005G035082F00LogValue q11EdgeS005G035082F00AtanValue q11EdgeS005G035082F00
    q11EdgeS005G035082F00LogArgument_exact q11EdgeS005G035082F00AtanArgument_exact q11EdgeS005G035082F00LogValue_exact q11EdgeS005G035082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082F00U = N3.frac (97966397811597553269) (257224193286442405000) := by simp only [q11EdgeS005G035082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 257224193286442405000 ≤ (97966397811597553269 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G035082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082F00LogValue.lo = N3.frac (-863261056513) (549755813888) := by simp only [q11EdgeS005G035082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082F00LogValue.hi = N3.frac (-1686056751) (1073741824) := by simp only [q11EdgeS005G035082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-863261056513 : Int) * (1099511627776 : Int) = (-863261056513 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.lo) = N3.frac (-863261056513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1073741824 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1686056751 : Int) * (2147483648 : Int) = (-1686056751 : Int) * 2 * 1073741824 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.hi) = N3.frac (-1686056751) (2147483648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082F00AtanValue.lo = N3.frac (543341387551) (549755813888) := by simp only [q11EdgeS005G035082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082F00AtanValue.hi = N3.frac (16979418361) (17179869184) := by simp only [q11EdgeS005G035082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-863261056513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1962772684289 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.lo) - (1 : Rat)) = N3.frac (-1962772684289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (97966397811597553269 : Int) * (-1962772684289 : Int) * (282820991463744739753622241280000 : Int) = (-192285769602793344925179796890741 : Int) * 257224193286442405000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.lo) - (1 : Rat))) = N3.frac (-192285769602793344925179796890741) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (543341387551 : Int) * (1767631196648404623460139008 : Int) = (438273222250426283110328125 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082F00AtanValue.lo) = N3.frac (438273222250426283110328125) (1767631196648404623460139008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-192285769602793344925179796890741 : Int) * 1767631196648404623460139008 + (438273222250426283110328125 : Int) * 282820991463744739753622241280000) * (282820991463744739753622241280000 : Int) = (-122162054042725139627527296890741 : Int) * 282820991463744739753622241280000 * 1767631196648404623460139008 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F00AtanValue.lo)) = N3.frac (-122162054042725139627527296890741) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1686056751 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (-3833540399 : Int) * 2147483648 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.hi) - (1 : Rat)) = N3.frac (-3833540399) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (552384748952626444831293440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (97966397811597553269 : Int) * (-3833540399 : Int) * (552384748952626444831293440000 : Int) = (-375558143755264411186266014331 : Int) * 257224193286442405000 * 2147483648 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.hi) - (1 : Rat))) = N3.frac (-375558143755264411186266014331) (552384748952626444831293440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55238474895262644483129344 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (16979418361 : Int) * (55238474895262644483129344 : Int) = (13696038195351028405796875 : Int) * 51444838657288481 * 17179869184 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082F00AtanValue.hi) = N3.frac (13696038195351028405796875) (55238474895262644483129344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (552384748952626444831293440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55238474895262644483129344 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (552384748952626444831293440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-375558143755264411186266014331 : Int) * 55238474895262644483129344 + (13696038195351028405796875 : Int) * 552384748952626444831293440000) * (552384748952626444831293440000 : Int) = (-238597761801754127128297264331 : Int) * 552384748952626444831293440000 * 55238474895262644483129344 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F00AtanValue.hi)) = N3.frac (-238597761801754127128297264331) (552384748952626444831293440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (282820991463744739753622241280000 : Nat) := by decide +kernel
  have hInt79 : (-474924432582 : Int) * 282820991463744739753622241280000 ≤ (-122162054042725139627527296890741 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-122162054042725139627527296890741 : Int) * 1099511627776 < ((-474924432582 : Int)+1) * 282820991463744739753622241280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F00AtanValue.lo))) = N3.frac (-474924432582) 1099511627776 := root129_rdn_cert (-474924432582 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552384748952626444831293440000 : Nat) := by decide +kernel
  have hInt83 : ((-474924432580 : Int)-1) * 552384748952626444831293440000 < (-238597761801754127128297264331 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-238597761801754127128297264331 : Int) * 1099511627776 ≤ (-474924432580 : Int) * 552384748952626444831293440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F00AtanValue.hi))) = N3.frac (-474924432580) 1099511627776 := root129_rup_cert (-474924432580 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082F00.g.lo = N3.frac (-237462216291) (549755813888) := by simp only [q11EdgeS005G035082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-474924432582 : Int) * 549755813888 = (-237462216291 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F00AtanValue.lo))) = q11EdgeS005G035082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082F00.g.hi = N3.frac (-118731108145) (274877906944) := by simp only [q11EdgeS005G035082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-474924432580 : Int) * 274877906944 = (-118731108145 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082F00AtanValue.hi))) = q11EdgeS005G035082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082F00.l.lo = N3.frac (-863261056513) (1099511627776) := by simp only [q11EdgeS005G035082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-863261056513 : Int) * 1099511627776 = (-863261056513 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.lo) = q11EdgeS005G035082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082F00.l.hi = N3.frac (-1686056751) (2147483648) := by simp only [q11EdgeS005G035082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1686056751 : Int) * 2147483648 = (-1686056751 : Int) * 2147483648 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082F00LogValue.hi) = q11EdgeS005G035082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082F00.a.lo = N3.frac (543341387551) (549755813888) := by simp only [q11EdgeS005G035082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (543341387551 : Int) * 549755813888 = (543341387551 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082F00AtanValue.lo = q11EdgeS005G035082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082F00.a.hi = N3.frac (16979418361) (17179869184) := by simp only [q11EdgeS005G035082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (16979418361 : Int) * 17179869184 = (16979418361 : Int) * 17179869184 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082F00AtanValue.hi = q11EdgeS005G035082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082F00_exact : edge (q11EdgeS005G035082X + frequencyEdge 0) q11EdgeS005G035082Y = q11EdgeS005G035082F00 := by
  rw [q11EdgeS005G035082F00U_exact]
  exact q11EdgeS005G035082F00AtU_exact

end Li2Lean.P0.Q11Data
end
