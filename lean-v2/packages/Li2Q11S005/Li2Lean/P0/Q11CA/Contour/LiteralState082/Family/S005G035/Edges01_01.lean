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

def q11EdgeS005G035082P01U : Rat := ((-63552385657019775553 : Rat) / 128612096643221202500)
def q11EdgeS005G035082P01LogArgument : Rat := ((5079938206693442120087938902714496455809 : Rat) / 16541071402965270504064395345546006250000)
def q11EdgeS005G035082P01AtanArgument : Rat := ((-63552385657019775553 : Rat) / 32265035006875000000)
theorem q11EdgeS005G035082P01U_exact : q11EdgeS005G035082X - pinnedEdge 1 = q11EdgeS005G035082P01U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 32 - (12 : Int) * 257224193286442405000) * (128612096643221202500 : Int) = (-63552385657019775553 : Int) * 257224193286442405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X - pinnedEdge 1) = N3.frac (-63552385657019775553) (128612096643221202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082P01U = N3.frac (-63552385657019775553) (128612096643221202500) := by simp only [q11EdgeS005G035082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-63552385657019775553 : Int) * 128612096643221202500 = (-63552385657019775553 : Int) * 128612096643221202500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X - pinnedEdge 1) = q11EdgeS005G035082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082P01LogArgument_exact : q11EdgeS005G035082P01U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082P01LogArgument := by
  have hBridge1 : q11EdgeS005G035082P01U = N3.frac (-63552385657019775553) (128612096643221202500) := by simp only [q11EdgeS005G035082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-63552385657019775553 : Int) * (-63552385657019775553 : Int) * (16541071402965270504064395345546006250000 : Int) = (4038905722698572888790673277714496455809 : Int) * 128612096643221202500 * 128612096643221202500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P01U * q11EdgeS005G035082P01U) = N3.frac (4038905722698572888790673277714496455809) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01U ^ 2) = (q11EdgeS005G035082P01U * q11EdgeS005G035082P01U) := pow_two q11EdgeS005G035082P01U
  have hBridge8 : (q11EdgeS005G035082P01U ^ 2) = N3.frac (4038905722698572888790673277714496455809) (16541071402965270504064395345546006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12906014002750000 : Int) * (12906014002750000 : Int) * (2646571424474443280650303255287361 : Int) = (166565197439179077007562500000000 : Int) * 51444838657288481 * 51444838657288481 := by decide +kernel
  have hBridge14 : (q11EdgeS005G035082Y * q11EdgeS005G035082Y) = N3.frac (166565197439179077007562500000000) (2646571424474443280650303255287361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G035082Y ^ 2) = (q11EdgeS005G035082Y * q11EdgeS005G035082Y) := pow_two q11EdgeS005G035082Y
  have hBridge16 : (q11EdgeS005G035082Y ^ 2) = N3.frac (166565197439179077007562500000000) (2646571424474443280650303255287361) := hBridge15.trans hBridge14
  have hInt17 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((4038905722698572888790673277714496455809 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 16541071402965270504064395345546006250000) * (16541071402965270504064395345546006250000 : Int) = (5079938206693442120087938902714496455809 : Int) * 16541071402965270504064395345546006250000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082P01U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (5079938206693442120087938902714496455809) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082P01LogArgument = N3.frac (5079938206693442120087938902714496455809) (16541071402965270504064395345546006250000) := by simp only [q11EdgeS005G035082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5079938206693442120087938902714496455809 : Int) * 16541071402965270504064395345546006250000 = (5079938206693442120087938902714496455809 : Int) * 16541071402965270504064395345546006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082P01U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082P01AtanArgument_exact : q11EdgeS005G035082P01U / q11EdgeS005G035082Y = q11EdgeS005G035082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G035082P01U = N3.frac (-63552385657019775553) (128612096643221202500) := by simp only [q11EdgeS005G035082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32265035006875000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-63552385657019775553 : Int) * 51444838657288481 * (32265035006875000000 : Int) = (-63552385657019775553 : Int) * 128612096643221202500 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P01U / q11EdgeS005G035082Y) = N3.frac (-63552385657019775553) (32265035006875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082P01AtanArgument = N3.frac (-63552385657019775553) (32265035006875000000) := by simp only [q11EdgeS005G035082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (32265035006875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (32265035006875000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-63552385657019775553 : Int) * 32265035006875000000 = (-63552385657019775553 : Int) * 32265035006875000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P01U / q11EdgeS005G035082Y) = q11EdgeS005G035082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082P01LogK : Int := -2
def q11EdgeS005G035082P01LogDown : Rat := ((675343330619 : Rat) / 549755813888)
def q11EdgeS005G035082P01LogUp : Rat := ((1350686661239 : Rat) / 1099511627776)
def q11EdgeS005G035082P01LogY : Rat := ((125587516731 : Rat) / 1225099144507)
theorem q11EdgeS005G035082P01LogK_exact : logRed q11EdgeS005G035082P01LogArgument = q11EdgeS005G035082P01LogK := by
  have hBridge1 : q11EdgeS005G035082P01LogArgument = N3.frac (5079938206693442120087938902714496455809) (16541071402965270504064395345546006250000) := by simp only [q11EdgeS005G035082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16541071402965270504064395345546006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4200764788224554413255256305724036712911 : Int) * 5079938206693442120087938902714496455809 + (1290099354822258160846312370758394539829 : Int) * 16541071402965270504064395345546006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082P01LogArgument.num = (5079938206693442120087938902714496455809 : Int) ∧ q11EdgeS005G035082P01LogArgument.den = (16541071402965270504064395345546006250000 : Nat) := N3.canonical hInt2 (-4200764788224554413255256305724036712911) (1290099354822258160846312370758394539829) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 5079938206693442120087938902714496455809 := by decide +kernel
  have hInt6 : (5079938206693442120087938902714496455809 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5079938206693442120087938902714496455809 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 16541071402965270504064395345546006250000 := by decide +kernel
  have hInt9 : (16541071402965270504064395345546006250000 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 16541071402965270504064395345546006250000 = 133 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5079938206693442120087938902714496455809 : Int) * 4 * (4135267850741317626016098836386501562500 : Int) = (5079938206693442120087938902714496455809 : Int) * 16541071402965270504064395345546006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082P01LogArgument / pow2z (-2 : Int)) = N3.frac (5079938206693442120087938902714496455809) (4135267850741317626016098836386501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (5079938206693442120087938902714496455809 : Int) * 3 ≤ (4 : Int) * 4135267850741317626016098836386501562500 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082P01LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (4135267850741317626016098836386501562500 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 4135267850741317626016098836386501562500 ≤ (5079938206693442120087938902714496455809 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082P01LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (131 : Int) - 133 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082P01LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5079938206693442120087938902714496455809 : Int) - (Nat.log2 16541071402965270504064395345546006250000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G035082P01LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G035082P01LogDown_exact : rdn (q11EdgeS005G035082P01LogArgument / pow2z q11EdgeS005G035082P01LogK) = q11EdgeS005G035082P01LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G035082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G035082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G035082P01LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G035082P01LogArgument = N3.frac (5079938206693442120087938902714496455809) (16541071402965270504064395345546006250000) := by simp only [q11EdgeS005G035082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5079938206693442120087938902714496455809 : Int) * 4 * (4135267850741317626016098836386501562500 : Int) = (5079938206693442120087938902714496455809 : Int) * 16541071402965270504064395345546006250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P01LogArgument / pow2z q11EdgeS005G035082P01LogK) = N3.frac (5079938206693442120087938902714496455809) (4135267850741317626016098836386501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (4135267850741317626016098836386501562500 : Nat) := by decide +kernel
  have hInt18 : (1350686661238 : Int) * 4135267850741317626016098836386501562500 ≤ (5079938206693442120087938902714496455809 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (5079938206693442120087938902714496455809 : Int) * 1099511627776 < ((1350686661238 : Int)+1) * 4135267850741317626016098836386501562500 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G035082P01LogArgument / pow2z q11EdgeS005G035082P01LogK)) = N3.frac (1350686661238) 1099511627776 := root129_rdn_cert (1350686661238 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P01LogDown = N3.frac (675343330619) (549755813888) := by simp only [q11EdgeS005G035082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1350686661238 : Int) * 549755813888 = (675343330619 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G035082P01LogArgument / pow2z q11EdgeS005G035082P01LogK)) = q11EdgeS005G035082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G035082P01LogUp_exact : rup (q11EdgeS005G035082P01LogArgument / pow2z q11EdgeS005G035082P01LogK) = q11EdgeS005G035082P01LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G035082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G035082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G035082P01LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G035082P01LogArgument = N3.frac (5079938206693442120087938902714496455809) (16541071402965270504064395345546006250000) := by simp only [q11EdgeS005G035082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4135267850741317626016098836386501562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5079938206693442120087938902714496455809 : Int) * 4 * (4135267850741317626016098836386501562500 : Int) = (5079938206693442120087938902714496455809 : Int) * 16541071402965270504064395345546006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082P01LogArgument / pow2z q11EdgeS005G035082P01LogK) = N3.frac (5079938206693442120087938902714496455809) (4135267850741317626016098836386501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (4135267850741317626016098836386501562500 : Nat) := by decide +kernel
  have hInt25 : ((1350686661239 : Int)-1) * 4135267850741317626016098836386501562500 < (5079938206693442120087938902714496455809 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (5079938206693442120087938902714496455809 : Int) * 1099511627776 ≤ (1350686661239 : Int) * 4135267850741317626016098836386501562500 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G035082P01LogArgument / pow2z q11EdgeS005G035082P01LogK)) = N3.frac (1350686661239) 1099511627776 := root129_rup_cert (1350686661239 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G035082P01LogUp = N3.frac (1350686661239) (1099511627776) := by simp only [q11EdgeS005G035082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1350686661239 : Int) * 1099511627776 = (1350686661239 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G035082P01LogArgument / pow2z q11EdgeS005G035082P01LogK)) = q11EdgeS005G035082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G035082P01LogY_exact : logCoordinate q11EdgeS005G035082P01LogDown = q11EdgeS005G035082P01LogY := by
  have hBridge1 : q11EdgeS005G035082P01LogDown = N3.frac (675343330619) (549755813888) := by simp only [q11EdgeS005G035082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((675343330619 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (125587516731 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082P01LogDown - (1 : Rat)) = N3.frac (125587516731) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((675343330619 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1225099144507 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P01LogDown + (1 : Rat)) = N3.frac (1225099144507) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125587516731 : Int) * 549755813888 * (1225099144507 : Int) = (125587516731 : Int) * 549755813888 * (1225099144507 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082P01LogDown - (1 : Rat)) / (q11EdgeS005G035082P01LogDown + (1 : Rat))) = N3.frac (125587516731) (1225099144507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082P01LogDown = ((q11EdgeS005G035082P01LogDown - (1 : Rat)) / (q11EdgeS005G035082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082P01LogDown = N3.frac (125587516731) (1225099144507) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (125587516731 : Int) * 1225099144507 = (125587516731 : Int) * 1225099144507 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082P01LogDown = q11EdgeS005G035082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082P01LogH0 : Rat := ((420342519828425757828302089277729478671437101879381034271196254364728307952194922897816177962987980783723717412988835604724 : Rat) / 418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695)
def q11EdgeS005G035082P01LogH1 : Rat := ((280855485520975721808024743663062236966356710450101568088096260452039891320964164032580104045062967 : Rat) / 837247456715654336463222733618312269455535393511714256831204734800935816844020864197879361778012165)
def q11EdgeS005G035082P01LogH2 : Rat := ((37470934320424235527738527121172171600347173035454762395679890468758607264 : Rat) / 185947399496293280514233622023762148133392745638753595258995185857344515695)
def q11EdgeS005G035082P01LogH3 : Rat := ((3568988302034347101539926057675285700952591013825 : Rat) / 24778649443788225025068450404337442154791017320411)
def q11EdgeS005G035082P01LogH4 : Rat := ((16651497071817548795340788 : Rat) / 148585923473306543559031851)
def q11EdgeS005G035082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P01LogP1 : Rat := ((15772224358659204926361 : Rat) / 1500867913871783268273049)
def q11EdgeS005G035082P01LogP2 : Rat := ((248763061219882768157363672137414611432702321 : Rat) / 2252604494889838638642586400394312923162819756401)
def q11EdgeS005G035082P01LogP3 : Rat := ((3923546813706866025288827841762284412735213771441754880222038783881 : Rat) / 3380861809023514191167884036795675420607140829795519913799912470133536649)
def q11EdgeS005G035082P01LogP4 : Rat := ((61883060627487141984306665274752286381450977307034945824898267666165987425255560598787041 : Rat) / 5074227010397905069474077173444316784579002384919480344431543847278398889963762813320480980472801)
def q11EdgeS005G035082P01LogP5 : Rat := ((976033516217237083560621999672440000381797340441522591948686313706062686276928874323002477131073862428326087801 : Rat) / 7615744507607759288277746487690326375046274493695455094608902899162897357993773445311019974797524903037079652130785840249)
def q11EdgeS005G035082P01LogP6 : Rat := ((15394219599349300850979575343811784424288740689304274627030944510588242765689183523137213173352390603354795883208695400107353425422161 : Rat) / 11430226571713748942778601411872779327423702177719620101149761088840716074180100068672677883983375914297781690487836348664719235492058096626149201)
theorem q11EdgeS005G035082P01LogH6_exact : hsum (q11EdgeS005G035082P01LogY ^ 2) 6 0 = q11EdgeS005G035082P01LogH6 := by
  have hBridge1 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge8 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082P01LogH5_exact : hsum (q11EdgeS005G035082P01LogY ^ 2) 5 1 = q11EdgeS005G035082P01LogH5 := by
  have hBridge1 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge8 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (15772224358659204926361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1500867913871783268273049 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH6)) = q11EdgeS005G035082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P01LogY ^ 2) 5 0 q11EdgeS005G035082P01LogH6 q11EdgeS005G035082P01LogH5 q11EdgeS005G035082P01LogH6_exact hBridge32
theorem q11EdgeS005G035082P01LogH4_exact : hsum (q11EdgeS005G035082P01LogY ^ 2) 4 2 = q11EdgeS005G035082P01LogH4 := by
  have hBridge1 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge8 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P01LogH4 = N3.frac (16651497071817548795340788) (148585923473306543559031851) := by simp only [q11EdgeS005G035082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16509547052589615951003539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (15772224358659204926361 : Int) * (1 : Int) * (16509547052589615951003539 : Int) = (15772224358659204926361 : Int) * 1500867913871783268273049 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH5) = N3.frac (15772224358659204926361) (16509547052589615951003539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16509547052589615951003539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (148585923473306543559031851 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16509547052589615951003539 + (15772224358659204926361 : Int) * 9) * (148585923473306543559031851 : Int) = (16651497071817548795340788 : Int) * 9 * 16509547052589615951003539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH5)) = N3.frac (16651497071817548795340788) (148585923473306543559031851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148585923473306543559031851 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (148585923473306543559031851 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16651497071817548795340788 : Int) * 148585923473306543559031851 = (16651497071817548795340788 : Int) * 148585923473306543559031851 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH5)) = q11EdgeS005G035082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P01LogY ^ 2) 4 1 q11EdgeS005G035082P01LogH5 q11EdgeS005G035082P01LogH4 q11EdgeS005G035082P01LogH5_exact hBridge32
theorem q11EdgeS005G035082P01LogH3_exact : hsum (q11EdgeS005G035082P01LogY ^ 2) 3 3 = q11EdgeS005G035082P01LogH3 := by
  have hBridge1 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge8 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P01LogH3 = N3.frac (3568988302034347101539926057675285700952591013825) (24778649443788225025068450404337442154791017320411) := by simp only [q11EdgeS005G035082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P01LogH4 = N3.frac (16651497071817548795340788) (148585923473306543559031851) := by simp only [q11EdgeS005G035082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (148585923473306543559031851 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24778649443788225025068450404337442154791017320411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (15772224358659204926361 : Int) * (16651497071817548795340788 : Int) * (24778649443788225025068450404337442154791017320411 : Int) = (29181238636029240815861714198508250268159968052 : Int) * 1500867913871783268273049 * 148585923473306543559031851 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH4) = N3.frac (29181238636029240815861714198508250268159968052) (24778649443788225025068450404337442154791017320411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24778649443788225025068450404337442154791017320411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24778649443788225025068450404337442154791017320411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 24778649443788225025068450404337442154791017320411 + (29181238636029240815861714198508250268159968052 : Int) * 7) * (24778649443788225025068450404337442154791017320411 : Int) = (3568988302034347101539926057675285700952591013825 : Int) * 7 * 24778649443788225025068450404337442154791017320411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH4)) = N3.frac (3568988302034347101539926057675285700952591013825) (24778649443788225025068450404337442154791017320411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24778649443788225025068450404337442154791017320411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24778649443788225025068450404337442154791017320411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3568988302034347101539926057675285700952591013825 : Int) * 24778649443788225025068450404337442154791017320411 = (3568988302034347101539926057675285700952591013825 : Int) * 24778649443788225025068450404337442154791017320411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH4)) = q11EdgeS005G035082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P01LogY ^ 2) 3 2 q11EdgeS005G035082P01LogH4 q11EdgeS005G035082P01LogH3 q11EdgeS005G035082P01LogH4_exact hBridge32
theorem q11EdgeS005G035082P01LogH2_exact : hsum (q11EdgeS005G035082P01LogY ^ 2) 2 4 = q11EdgeS005G035082P01LogH2 := by
  have hBridge1 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge8 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P01LogH2 = N3.frac (37470934320424235527738527121172171600347173035454762395679890468758607264) (185947399496293280514233622023762148133392745638753595258995185857344515695) := by simp only [q11EdgeS005G035082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P01LogH3 = N3.frac (3568988302034347101539926057675285700952591013825) (24778649443788225025068450404337442154791017320411) := by simp only [q11EdgeS005G035082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24778649443788225025068450404337442154791017320411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37189479899258656102846724404752429626678549127750719051799037171468903139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (15772224358659204926361 : Int) * (3568988302034347101539926057675285700952591013825 : Int) * (37189479899258656102846724404752429626678549127750719051799037171468903139 : Int) = (56290884233115884978360543283948394733724781540808668776170659457940825 : Int) * 1500867913871783268273049 * 24778649443788225025068450404337442154791017320411 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH3) = N3.frac (56290884233115884978360543283948394733724781540808668776170659457940825) (37189479899258656102846724404752429626678549127750719051799037171468903139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37189479899258656102846724404752429626678549127750719051799037171468903139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (185947399496293280514233622023762148133392745638753595258995185857344515695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37189479899258656102846724404752429626678549127750719051799037171468903139 + (56290884233115884978360543283948394733724781540808668776170659457940825 : Int) * 5) * (185947399496293280514233622023762148133392745638753595258995185857344515695 : Int) = (37470934320424235527738527121172171600347173035454762395679890468758607264 : Int) * 5 * 37189479899258656102846724404752429626678549127750719051799037171468903139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH3)) = N3.frac (37470934320424235527738527121172171600347173035454762395679890468758607264) (185947399496293280514233622023762148133392745638753595258995185857344515695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (185947399496293280514233622023762148133392745638753595258995185857344515695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (185947399496293280514233622023762148133392745638753595258995185857344515695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37470934320424235527738527121172171600347173035454762395679890468758607264 : Int) * 185947399496293280514233622023762148133392745638753595258995185857344515695 = (37470934320424235527738527121172171600347173035454762395679890468758607264 : Int) * 185947399496293280514233622023762148133392745638753595258995185857344515695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH3)) = q11EdgeS005G035082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P01LogY ^ 2) 2 3 q11EdgeS005G035082P01LogH3 q11EdgeS005G035082P01LogH2 q11EdgeS005G035082P01LogH3_exact hBridge32
theorem q11EdgeS005G035082P01LogH1_exact : hsum (q11EdgeS005G035082P01LogY ^ 2) 1 5 = q11EdgeS005G035082P01LogH1 := by
  have hBridge1 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge8 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P01LogH1 = N3.frac (280855485520975721808024743663062236966356710450101568088096260452039891320964164032580104045062967) (837247456715654336463222733618312269455535393511714256831204734800935816844020864197879361778012165) := by simp only [q11EdgeS005G035082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P01LogH2 = N3.frac (37470934320424235527738527121172171600347173035454762395679890468758607264) (185947399496293280514233622023762148133392745638753595258995185857344515695) := by simp only [q11EdgeS005G035082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (185947399496293280514233622023762148133392745638753595258995185857344515695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (279082485571884778821074244539437423151845131170571418943734911600311938948006954732626453926004055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (15772224358659204926361 : Int) * (37470934320424235527738527121172171600347173035454762395679890468758607264 : Int) * (279082485571884778821074244539437423151845131170571418943734911600311938948006954732626453926004055 : Int) = (590999983030314328983499707874937938170526426510049714787116283909317457652403099984550039686304 : Int) * 1500867913871783268273049 * 185947399496293280514233622023762148133392745638753595258995185857344515695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH2) = N3.frac (590999983030314328983499707874937938170526426510049714787116283909317457652403099984550039686304) (279082485571884778821074244539437423151845131170571418943734911600311938948006954732626453926004055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (279082485571884778821074244539437423151845131170571418943734911600311938948006954732626453926004055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (837247456715654336463222733618312269455535393511714256831204734800935816844020864197879361778012165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 279082485571884778821074244539437423151845131170571418943734911600311938948006954732626453926004055 + (590999983030314328983499707874937938170526426510049714787116283909317457652403099984550039686304 : Int) * 3) * (837247456715654336463222733618312269455535393511714256831204734800935816844020864197879361778012165 : Int) = (280855485520975721808024743663062236966356710450101568088096260452039891320964164032580104045062967 : Int) * 3 * 279082485571884778821074244539437423151845131170571418943734911600311938948006954732626453926004055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH2)) = N3.frac (280855485520975721808024743663062236966356710450101568088096260452039891320964164032580104045062967) (837247456715654336463222733618312269455535393511714256831204734800935816844020864197879361778012165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (837247456715654336463222733618312269455535393511714256831204734800935816844020864197879361778012165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (837247456715654336463222733618312269455535393511714256831204734800935816844020864197879361778012165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (280855485520975721808024743663062236966356710450101568088096260452039891320964164032580104045062967 : Int) * 837247456715654336463222733618312269455535393511714256831204734800935816844020864197879361778012165 = (280855485520975721808024743663062236966356710450101568088096260452039891320964164032580104045062967 : Int) * 837247456715654336463222733618312269455535393511714256831204734800935816844020864197879361778012165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH2)) = q11EdgeS005G035082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P01LogY ^ 2) 1 4 q11EdgeS005G035082P01LogH2 q11EdgeS005G035082P01LogH1 q11EdgeS005G035082P01LogH2_exact hBridge32
theorem q11EdgeS005G035082P01LogH0_exact : hsum (q11EdgeS005G035082P01LogY ^ 2) 0 6 = q11EdgeS005G035082P01LogH0 := by
  have hBridge1 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge8 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P01LogH0 = N3.frac (420342519828425757828302089277729478671437101879381034271196254364728307952194922897816177962987980783723717412988835604724) (418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695) := by simp only [q11EdgeS005G035082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P01LogH1 = N3.frac (280855485520975721808024743663062236966356710450101568088096260452039891320964164032580104045062967) (837247456715654336463222733618312269455535393511714256831204734800935816844020864197879361778012165) := by simp only [q11EdgeS005G035082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (837247456715654336463222733618312269455535393511714256831204734800935816844020864197879361778012165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (15772224358659204926361 : Int) * (280855485520975721808024743663062236966356710450101568088096260452039891320964164032580104045062967 : Int) * (418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 : Int) = (1476571909998996973026032454761528043892004726131004067706594910768953262537383405710079349124111116684336545795614391029 : Int) * 1500867913871783268273049 * 837247456715654336463222733618312269455535393511714256831204734800935816844020864197879361778012165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH1) = N3.frac (1476571909998996973026032454761528043892004726131004067706594910768953262537383405710079349124111116684336545795614391029) (418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 + (1476571909998996973026032454761528043892004726131004067706594910768953262537383405710079349124111116684336545795614391029 : Int) * 1) * (418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 : Int) = (420342519828425757828302089277729478671437101879381034271196254364728307952194922897816177962987980783723717412988835604724 : Int) * 1 * 418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH1)) = N3.frac (420342519828425757828302089277729478671437101879381034271196254364728307952194922897816177962987980783723717412988835604724) (418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (420342519828425757828302089277729478671437101879381034271196254364728307952194922897816177962987980783723717412988835604724 : Int) * 418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 = (420342519828425757828302089277729478671437101879381034271196254364728307952194922897816177962987980783723717412988835604724 : Int) * 418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P01LogY ^ 2) * q11EdgeS005G035082P01LogH1)) = q11EdgeS005G035082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P01LogY ^ 2) 0 5 q11EdgeS005G035082P01LogH1 q11EdgeS005G035082P01LogH0 q11EdgeS005G035082P01LogH1_exact hBridge32
theorem q11EdgeS005G035082P01LogP0_exact : (q11EdgeS005G035082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P01LogP0 := by
  have hBridge1 : q11EdgeS005G035082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082P01LogP1_exact : (q11EdgeS005G035082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P01LogP1 := by
  have hBridge1 : q11EdgeS005G035082P01LogP1 = N3.frac (15772224358659204926361) (1500867913871783268273049) := by simp only [q11EdgeS005G035082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge10 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (15772224358659204926361 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1 * 1500867913871783268273049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P01LogP0 * (q11EdgeS005G035082P01LogY ^ 2)) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15772224358659204926361 : Int) * 1500867913871783268273049 = (15772224358659204926361 : Int) * 1500867913871783268273049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P01LogP0 * (q11EdgeS005G035082P01LogY ^ 2)) = q11EdgeS005G035082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P01LogY ^ 2) 0 q11EdgeS005G035082P01LogP0 q11EdgeS005G035082P01LogP1 q11EdgeS005G035082P01LogP0_exact hBridge19
theorem q11EdgeS005G035082P01LogP2_exact : (q11EdgeS005G035082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P01LogP2 := by
  have hBridge1 : q11EdgeS005G035082P01LogP2 = N3.frac (248763061219882768157363672137414611432702321) (2252604494889838638642586400394312923162819756401) := by simp only [q11EdgeS005G035082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P01LogP1 = N3.frac (15772224358659204926361) (1500867913871783268273049) := by simp only [q11EdgeS005G035082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge10 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge9.trans hBridge8
  have hInt11 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2252604494889838638642586400394312923162819756401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15772224358659204926361 : Int) * (15772224358659204926361 : Int) * (2252604494889838638642586400394312923162819756401 : Int) = (248763061219882768157363672137414611432702321 : Int) * 1500867913871783268273049 * 1500867913871783268273049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P01LogP1 * (q11EdgeS005G035082P01LogY ^ 2)) = N3.frac (248763061219882768157363672137414611432702321) (2252604494889838638642586400394312923162819756401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2252604494889838638642586400394312923162819756401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2252604494889838638642586400394312923162819756401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (248763061219882768157363672137414611432702321 : Int) * 2252604494889838638642586400394312923162819756401 = (248763061219882768157363672137414611432702321 : Int) * 2252604494889838638642586400394312923162819756401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P01LogP1 * (q11EdgeS005G035082P01LogY ^ 2)) = q11EdgeS005G035082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P01LogY ^ 2) 1 q11EdgeS005G035082P01LogP1 q11EdgeS005G035082P01LogP2 q11EdgeS005G035082P01LogP1_exact hBridge19
theorem q11EdgeS005G035082P01LogP3_exact : (q11EdgeS005G035082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P01LogP3 := by
  have hBridge1 : q11EdgeS005G035082P01LogP3 = N3.frac (3923546813706866025288827841762284412735213771441754880222038783881) (3380861809023514191167884036795675420607140829795519913799912470133536649) := by simp only [q11EdgeS005G035082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P01LogP2 = N3.frac (248763061219882768157363672137414611432702321) (2252604494889838638642586400394312923162819756401) := by simp only [q11EdgeS005G035082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge10 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge9.trans hBridge8
  have hInt11 : (2252604494889838638642586400394312923162819756401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3380861809023514191167884036795675420607140829795519913799912470133536649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (248763061219882768157363672137414611432702321 : Int) * (15772224358659204926361 : Int) * (3380861809023514191167884036795675420607140829795519913799912470133536649 : Int) = (3923546813706866025288827841762284412735213771441754880222038783881 : Int) * 2252604494889838638642586400394312923162819756401 * 1500867913871783268273049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P01LogP2 * (q11EdgeS005G035082P01LogY ^ 2)) = N3.frac (3923546813706866025288827841762284412735213771441754880222038783881) (3380861809023514191167884036795675420607140829795519913799912470133536649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3380861809023514191167884036795675420607140829795519913799912470133536649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3380861809023514191167884036795675420607140829795519913799912470133536649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3923546813706866025288827841762284412735213771441754880222038783881 : Int) * 3380861809023514191167884036795675420607140829795519913799912470133536649 = (3923546813706866025288827841762284412735213771441754880222038783881 : Int) * 3380861809023514191167884036795675420607140829795519913799912470133536649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P01LogP2 * (q11EdgeS005G035082P01LogY ^ 2)) = q11EdgeS005G035082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P01LogY ^ 2) 2 q11EdgeS005G035082P01LogP2 q11EdgeS005G035082P01LogP3 q11EdgeS005G035082P01LogP2_exact hBridge19
theorem q11EdgeS005G035082P01LogP4_exact : (q11EdgeS005G035082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P01LogP4 := by
  have hBridge1 : q11EdgeS005G035082P01LogP4 = N3.frac (61883060627487141984306665274752286381450977307034945824898267666165987425255560598787041) (5074227010397905069474077173444316784579002384919480344431543847278398889963762813320480980472801) := by simp only [q11EdgeS005G035082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P01LogP3 = N3.frac (3923546813706866025288827841762284412735213771441754880222038783881) (3380861809023514191167884036795675420607140829795519913799912470133536649) := by simp only [q11EdgeS005G035082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge10 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge9.trans hBridge8
  have hInt11 : (3380861809023514191167884036795675420607140829795519913799912470133536649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5074227010397905069474077173444316784579002384919480344431543847278398889963762813320480980472801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3923546813706866025288827841762284412735213771441754880222038783881 : Int) * (15772224358659204926361 : Int) * (5074227010397905069474077173444316784579002384919480344431543847278398889963762813320480980472801 : Int) = (61883060627487141984306665274752286381450977307034945824898267666165987425255560598787041 : Int) * 3380861809023514191167884036795675420607140829795519913799912470133536649 * 1500867913871783268273049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P01LogP3 * (q11EdgeS005G035082P01LogY ^ 2)) = N3.frac (61883060627487141984306665274752286381450977307034945824898267666165987425255560598787041) (5074227010397905069474077173444316784579002384919480344431543847278398889963762813320480980472801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5074227010397905069474077173444316784579002384919480344431543847278398889963762813320480980472801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5074227010397905069474077173444316784579002384919480344431543847278398889963762813320480980472801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61883060627487141984306665274752286381450977307034945824898267666165987425255560598787041 : Int) * 5074227010397905069474077173444316784579002384919480344431543847278398889963762813320480980472801 = (61883060627487141984306665274752286381450977307034945824898267666165987425255560598787041 : Int) * 5074227010397905069474077173444316784579002384919480344431543847278398889963762813320480980472801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P01LogP3 * (q11EdgeS005G035082P01LogY ^ 2)) = q11EdgeS005G035082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P01LogY ^ 2) 3 q11EdgeS005G035082P01LogP3 q11EdgeS005G035082P01LogP4 q11EdgeS005G035082P01LogP3_exact hBridge19
theorem q11EdgeS005G035082P01LogP5_exact : (q11EdgeS005G035082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P01LogP5 := by
  have hBridge1 : q11EdgeS005G035082P01LogP5 = N3.frac (976033516217237083560621999672440000381797340441522591948686313706062686276928874323002477131073862428326087801) (7615744507607759288277746487690326375046274493695455094608902899162897357993773445311019974797524903037079652130785840249) := by simp only [q11EdgeS005G035082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P01LogP4 = N3.frac (61883060627487141984306665274752286381450977307034945824898267666165987425255560598787041) (5074227010397905069474077173444316784579002384919480344431543847278398889963762813320480980472801) := by simp only [q11EdgeS005G035082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge10 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge9.trans hBridge8
  have hInt11 : (5074227010397905069474077173444316784579002384919480344431543847278398889963762813320480980472801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7615744507607759288277746487690326375046274493695455094608902899162897357993773445311019974797524903037079652130785840249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61883060627487141984306665274752286381450977307034945824898267666165987425255560598787041 : Int) * (15772224358659204926361 : Int) * (7615744507607759288277746487690326375046274493695455094608902899162897357993773445311019974797524903037079652130785840249 : Int) = (976033516217237083560621999672440000381797340441522591948686313706062686276928874323002477131073862428326087801 : Int) * 5074227010397905069474077173444316784579002384919480344431543847278398889963762813320480980472801 * 1500867913871783268273049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P01LogP4 * (q11EdgeS005G035082P01LogY ^ 2)) = N3.frac (976033516217237083560621999672440000381797340441522591948686313706062686276928874323002477131073862428326087801) (7615744507607759288277746487690326375046274493695455094608902899162897357993773445311019974797524903037079652130785840249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7615744507607759288277746487690326375046274493695455094608902899162897357993773445311019974797524903037079652130785840249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7615744507607759288277746487690326375046274493695455094608902899162897357993773445311019974797524903037079652130785840249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (976033516217237083560621999672440000381797340441522591948686313706062686276928874323002477131073862428326087801 : Int) * 7615744507607759288277746487690326375046274493695455094608902899162897357993773445311019974797524903037079652130785840249 = (976033516217237083560621999672440000381797340441522591948686313706062686276928874323002477131073862428326087801 : Int) * 7615744507607759288277746487690326375046274493695455094608902899162897357993773445311019974797524903037079652130785840249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P01LogP4 * (q11EdgeS005G035082P01LogY ^ 2)) = q11EdgeS005G035082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P01LogY ^ 2) 4 q11EdgeS005G035082P01LogP4 q11EdgeS005G035082P01LogP5 q11EdgeS005G035082P01LogP4_exact hBridge19
theorem q11EdgeS005G035082P01LogP6_exact : (q11EdgeS005G035082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P01LogP6 := by
  have hBridge1 : q11EdgeS005G035082P01LogP6 = N3.frac (15394219599349300850979575343811784424288740689304274627030944510588242765689183523137213173352390603354795883208695400107353425422161) (11430226571713748942778601411872779327423702177719620101149761088840716074180100068672677883983375914297781690487836348664719235492058096626149201) := by simp only [q11EdgeS005G035082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P01LogP5 = N3.frac (976033516217237083560621999672440000381797340441522591948686313706062686276928874323002477131073862428326087801) (7615744507607759288277746487690326375046274493695455094608902899162897357993773445311019974797524903037079652130785840249) := by simp only [q11EdgeS005G035082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge10 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge9.trans hBridge8
  have hInt11 : (7615744507607759288277746487690326375046274493695455094608902899162897357993773445311019974797524903037079652130785840249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11430226571713748942778601411872779327423702177719620101149761088840716074180100068672677883983375914297781690487836348664719235492058096626149201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (976033516217237083560621999672440000381797340441522591948686313706062686276928874323002477131073862428326087801 : Int) * (15772224358659204926361 : Int) * (11430226571713748942778601411872779327423702177719620101149761088840716074180100068672677883983375914297781690487836348664719235492058096626149201 : Int) = (15394219599349300850979575343811784424288740689304274627030944510588242765689183523137213173352390603354795883208695400107353425422161 : Int) * 7615744507607759288277746487690326375046274493695455094608902899162897357993773445311019974797524903037079652130785840249 * 1500867913871783268273049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P01LogP5 * (q11EdgeS005G035082P01LogY ^ 2)) = N3.frac (15394219599349300850979575343811784424288740689304274627030944510588242765689183523137213173352390603354795883208695400107353425422161) (11430226571713748942778601411872779327423702177719620101149761088840716074180100068672677883983375914297781690487836348664719235492058096626149201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11430226571713748942778601411872779327423702177719620101149761088840716074180100068672677883983375914297781690487836348664719235492058096626149201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11430226571713748942778601411872779327423702177719620101149761088840716074180100068672677883983375914297781690487836348664719235492058096626149201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15394219599349300850979575343811784424288740689304274627030944510588242765689183523137213173352390603354795883208695400107353425422161 : Int) * 11430226571713748942778601411872779327423702177719620101149761088840716074180100068672677883983375914297781690487836348664719235492058096626149201 = (15394219599349300850979575343811784424288740689304274627030944510588242765689183523137213173352390603354795883208695400107353425422161 : Int) * 11430226571713748942778601411872779327423702177719620101149761088840716074180100068672677883983375914297781690487836348664719235492058096626149201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P01LogP5 * (q11EdgeS005G035082P01LogY ^ 2)) = q11EdgeS005G035082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P01LogY ^ 2) 5 q11EdgeS005G035082P01LogP5 q11EdgeS005G035082P01LogP6 q11EdgeS005G035082P01LogP5_exact hBridge19
def q11EdgeS005G035082P01LogPositive : QI := ⟨((-1298025556605 : Rat) / 1099511627776), ((-649012778301 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082P01LogPositive_exact : logPos q11EdgeS005G035082P01LogArgument q11EdgeS005G035082P01LogK = q11EdgeS005G035082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082P01LogArgument q11EdgeS005G035082P01LogK q11EdgeS005G035082P01LogDown q11EdgeS005G035082P01LogUp q11EdgeS005G035082P01LogY q11EdgeS005G035082P01LogH0 q11EdgeS005G035082P01LogP6 q11EdgeS005G035082P01LogPositive
    q11EdgeS005G035082P01LogDown_exact q11EdgeS005G035082P01LogUp_exact q11EdgeS005G035082P01LogY_exact q11EdgeS005G035082P01LogH0_exact q11EdgeS005G035082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P01LogDown = N3.frac (675343330619) (549755813888) := by simp only [q11EdgeS005G035082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P01LogUp = N3.frac (1350686661239) (1099511627776) := by simp only [q11EdgeS005G035082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P01LogY = N3.frac (125587516731) (1225099144507) := by simp only [q11EdgeS005G035082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082P01LogH0 = N3.frac (420342519828425757828302089277729478671437101879381034271196254364728307952194922897816177962987980783723717412988835604724) (418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695) := by simp only [q11EdgeS005G035082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P01LogP6 = N3.frac (15394219599349300850979575343811784424288740689304274627030944510588242765689183523137213173352390603354795883208695400107353425422161) (11430226571713748942778601411872779327423702177719620101149761088840716074180100068672677883983375914297781690487836348664719235492058096626149201) := by simp only [q11EdgeS005G035082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (675343330619 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1225099144507 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1225099144507 ≤ (125587516731 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G035082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (125587516731 : Int) * (420342519828425757828302089277729478671437101879381034271196254364728307952194922897816177962987980783723717412988835604724 : Int) * (513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365 : Int) = (52789773241703119110653242862489106608341014684090917185457943986414848151215600227602744253289226535427808853085251428224483852637244 : Int) * 1225099144507 * 418865947918426760855276056822967950627545097153250030203489659453959354689657539492106098613863869667039380867193221213695 := by decide +kernel
  have hBridge21 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogH0) = N3.frac (52789773241703119110653242862489106608341014684090917185457943986414848151215600227602744253289226535427808853085251428224483852637244) (513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (52789773241703119110653242862489106608341014684090917185457943986414848151215600227602744253289226535427808853085251428224483852637244 : Int) * (513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365 : Int) = (105579546483406238221306485724978213216682029368181834370915887972829696302431200455205488506578453070855617706170502856448967705274488 : Int) * 1 * 513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogH0)) = N3.frac (105579546483406238221306485724978213216682029368181834370915887972829696302431200455205488506578453070855617706170502856448967705274488) (513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (11430226571713748942778601411872779327423702177719620101149761088840716074180100068672677883983375914297781690487836348664719235492058096626149201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (14003160794527693314687840285191284306747172382239059462027613117026198086867324145574549626672812830016001298664496570238566107174667445369438129150841588907 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (125587516731 : Int) * (15394219599349300850979575343811784424288740689304274627030944510588242765689183523137213173352390603354795883208695400107353425422161 : Int) * (14003160794527693314687840285191284306747172382239059462027613117026198086867324145574549626672812830016001298664496570238566107174667445369438129150841588907 : Int) = (1933321811493968437335549956230237553700327424092921062472067528578233544987880048457724285017106958257667612711561955525664987511335805325675691 : Int) * 1225099144507 * 11430226571713748942778601411872779327423702177719620101149761088840716074180100068672677883983375914297781690487836348664719235492058096626149201 := by decide +kernel
  have hBridge31 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogP6) = N3.frac (1933321811493968437335549956230237553700327424092921062472067528578233544987880048457724285017106958257667612711561955525664987511335805325675691) (14003160794527693314687840285191284306747172382239059462027613117026198086867324145574549626672812830016001298664496570238566107174667445369438129150841588907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1225099144507 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (125587516731 : Int) * (125587516731 : Int) * (1500867913871783268273049 : Int) = (15772224358659204926361 : Int) * 1225099144507 * 1225099144507 := by decide +kernel
  have hBridge36 : (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) = N3.frac (15772224358659204926361) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G035082P01LogY ^ 2) = (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogY) := pow_two q11EdgeS005G035082P01LogY
  have hBridge38 : (q11EdgeS005G035082P01LogY ^ 2) = N3.frac (15772224358659204926361) (1500867913871783268273049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1500867913871783268273049 - (15772224358659204926361 : Int) * 1) * (1500867913871783268273049 : Int) = (1485095689513124063346688 : Int) * 1 * 1500867913871783268273049 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G035082P01LogY ^ 2)) = N3.frac (1485095689513124063346688) (1500867913871783268273049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (14003160794527693314687840285191284306747172382239059462027613117026198086867324145574549626672812830016001298664496570238566107174667445369438129150841588907 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1500867913871783268273049 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (13856005277549575632290390297444495458885591317306260699224101297403543142682119948012367217241592950110140023854284268548594869386559657227110685132334301184 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1485095689513124063346688 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1933321811493968437335549956230237553700327424092921062472067528578233544987880048457724285017106958257667612711561955525664987511335805325675691 : Int) * 1500867913871783268273049 * (13856005277549575632290390297444495458885591317306260699224101297403543142682119948012367217241592950110140023854284268548594869386559657227110685132334301184 : Int) = (1933321811493968437335549956230237553700327424092921062472067528578233544987880048457724285017106958257667612711561955525664987511335805325675691 : Int) * 14003160794527693314687840285191284306747172382239059462027613117026198086867324145574549626672812830016001298664496570238566107174667445369438129150841588907 * (1485095689513124063346688 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogP6) / ((1 : Rat) - (q11EdgeS005G035082P01LogY ^ 2))) = N3.frac (1933321811493968437335549956230237553700327424092921062472067528578233544987880048457724285017106958257667612711561955525664987511335805325675691) (13856005277549575632290390297444495458885591317306260699224101297403543142682119948012367217241592950110140023854284268548594869386559657227110685132334301184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (13856005277549575632290390297444495458885591317306260699224101297403543142682119948012367217241592950110140023854284268548594869386559657227110685132334301184 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6928002638774787816145195148722247729442795658653130349612050648701771571341059974006183608620796475055070011927142134274297434693279828613555342566167150592 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1933321811493968437335549956230237553700327424092921062472067528578233544987880048457724285017106958257667612711561955525664987511335805325675691 : Int) * (6928002638774787816145195148722247729442795658653130349612050648701771571341059974006183608620796475055070011927142134274297434693279828613555342566167150592 : Int) = (1933321811493968437335549956230237553700327424092921062472067528578233544987880048457724285017106958257667612711561955525664987511335805325675691 : Int) * 1 * 13856005277549575632290390297444495458885591317306260699224101297403543142682119948012367217241592950110140023854284268548594869386559657227110685132334301184 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogP6) / ((1 : Rat) - (q11EdgeS005G035082P01LogY ^ 2)))) = N3.frac (1933321811493968437335549956230237553700327424092921062472067528578233544987880048457724285017106958257667612711561955525664987511335805325675691) (6928002638774787816145195148722247729442795658653130349612050648701771571341059974006183608620796475055070011927142134274297434693279828613555342566167150592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS005G035082P01LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G035082P01LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G035082P01LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G035082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1350686661239 : Int) * 549755813888 - (675343330619 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G035082P01LogUp - q11EdgeS005G035082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1350686661238 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (675343330619 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1350686661238 : Int) = (1 : Int) * 1099511627776 * (675343330619 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G035082P01LogUp - q11EdgeS005G035082P01LogDown) / q11EdgeS005G035082P01LogDown) = N3.frac (1) (1350686661238) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (6928002638774787816145195148722247729442795658653130349612050648701771571341059974006183608620796475055070011927142134274297434693279828613555342566167150592 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((105579546483406238221306485724978213216682029368181834370915887972829696302431200455205488506578453070855617706170502856448967705274488 : Int) * 6928002638774787816145195148722247729442795658653130349612050648701771571341059974006183608620796475055070011927142134274297434693279828613555342566167150592 - (1933321811493968437335549956230237553700327424092921062472067528578233544987880048457724285017106958257667612711561955525664987511335805325675691 : Int) * 513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365) * (381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560 : Int) = (78397864691522227458385443108350046305876301421398314523930418032989018472015752534227898946084058455137113049399235617835008480133290448619398295012560684867 : Int) * 513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365 * 6928002638774787816145195148722247729442795658653130349612050648701771571341059974006183608620796475055070011927142134274297434693279828613555342566167150592 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogP6) / ((1 : Rat) - (q11EdgeS005G035082P01LogY ^ 2))))) = N3.frac (78397864691522227458385443108350046305876301421398314523930418032989018472015752534227898946084058455137113049399235617835008480133290448619398295012560684867) (381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G035082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (36338819993268330563353131597492563735900283930389611170641211097583526270271139008554468009390240299990544381713182199963222399533309037565760025133056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((78397864691522227458385443108350046305876301421398314523930418032989018472015752534227898946084058455137113049399235617835008480133290448619398295012560684867 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560) * (36338819993268330563353131597492563735900283930389611170641211097583526270271139008554468009390240299990544381713182199963222399533309037565760025133056000000000000000000000 : Int) = (-42899698244678913856513043008167709240724374118160880326884509296169096393114764027991913849763367916515045826173834412538698177385247225121436841821834289965300941659920941 : Int) * 381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogP6) / ((1 : Rat) - (q11EdgeS005G035082P01LogY ^ 2))))) + ((q11EdgeS005G035082P01LogK : Rat) * L2.hi)) = N3.frac (-42899698244678913856513043008167709240724374118160880326884509296169096393114764027991913849763367916515045826173834412538698177385247225121436841821834289965300941659920941) (36338819993268330563353131597492563735900283930389611170641211097583526270271139008554468009390240299990544381713182199963222399533309037565760025133056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (6928002638774787816145195148722247729442795658653130349612050648701771571341059974006183608620796475055070011927142134274297434693279828613555342566167150592 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((105579546483406238221306485724978213216682029368181834370915887972829696302431200455205488506578453070855617706170502856448967705274488 : Int) * 6928002638774787816145195148722247729442795658653130349612050648701771571341059974006183608620796475055070011927142134274297434693279828613555342566167150592 + (1933321811493968437335549956230237553700327424092921062472067528578233544987880048457724285017106958257667612711561955525664987511335805325675691 : Int) * 513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365) * (381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560 : Int) = (78397864691734892857649779636456956801061627552305350540580639349860945900159358224176565751414408126488994814807579055233280295241113597245645233598385010877 : Int) * 513152314457978242145133772851138356662484512312008813076967092923066370184249230112581748691522005258846492435877359091167348732423365 * 6928002638774787816145195148722247729442795658653130349612050648701771571341059974006183608620796475055070011927142134274297434693279828613555342566167150592 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogP6) / ((1 : Rat) - (q11EdgeS005G035082P01LogY ^ 2))))) = N3.frac (78397864691734892857649779636456956801061627552305350540580639349860945900159358224176565751414408126488994814807579055233280295241113597245645233598385010877) (381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1350686661238 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((78397864691734892857649779636456956801061627552305350540580639349860945900159358224176565751414408126488994814807579055233280295241113597245645233598385010877 : Int) * 1350686661238 + (1 : Int) * 381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560) * (381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560 : Int) = (78397864692017001325933136374542450361374041237839629540962922511490302801915871901485849583433187903609836773854118024794420088439630339040049765758547703997 : Int) * 381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560 * 1350686661238 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogP6) / ((1 : Rat) - (q11EdgeS005G035082P01LogY ^ 2))))) + ((q11EdgeS005G035082P01LogUp - q11EdgeS005G035082P01LogDown) / q11EdgeS005G035082P01LogDown)) = N3.frac (78397864692017001325933136374542450361374041237839629540962922511490302801915871901485849583433187903609836773854118024794420088439630339040049765758547703997) (381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G035082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (36338819993268330563353131597492563735900283930389611170641211097583526270271139008554468009390240299990544381713182199963222399533309037565760025133056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((78397864692017001325933136374542450361374041237839629540962922511490302801915871901485849583433187903609836773854118024794420088439630339040049765758547703997 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560) * (36338819993268330563353131597492563735900283930389611170641211097583526270271139008554468009390240299990544381713182199963222399533309037565760025133056000000000000000000000 : Int) = (-42899698244631728543449443082510662854456358134312235854068880099911206772490465461305746560964401885858860302053201285400992440307693902788022364610621387869745532449498579 : Int) * 381040145132613329887985733179723625119353761225922169228662785678597436423758298570340098474143806128028850655992817385086358908130390573745543841139193282560 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogP6) / ((1 : Rat) - (q11EdgeS005G035082P01LogY ^ 2))))) + ((q11EdgeS005G035082P01LogUp - q11EdgeS005G035082P01LogDown) / q11EdgeS005G035082P01LogDown)) + ((q11EdgeS005G035082P01LogK : Rat) * L2.lo)) = N3.frac (-42899698244631728543449443082510662854456358134312235854068880099911206772490465461305746560964401885858860302053201285400992440307693902788022364610621387869745532449498579) (36338819993268330563353131597492563735900283930389611170641211097583526270271139008554468009390240299990544381713182199963222399533309037565760025133056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (36338819993268330563353131597492563735900283930389611170641211097583526270271139008554468009390240299990544381713182199963222399533309037565760025133056000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1298025556605 : Int) * 36338819993268330563353131597492563735900283930389611170641211097583526270271139008554468009390240299990544381713182199963222399533309037565760025133056000000000000000000000 ≤ (-42899698244678913856513043008167709240724374118160880326884509296169096393114764027991913849763367916515045826173834412538698177385247225121436841821834289965300941659920941 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-42899698244678913856513043008167709240724374118160880326884509296169096393114764027991913849763367916515045826173834412538698177385247225121436841821834289965300941659920941 : Int) * 1099511627776 < ((-1298025556605 : Int)+1) * 36338819993268330563353131597492563735900283930389611170641211097583526270271139008554468009390240299990544381713182199963222399533309037565760025133056000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogP6) / ((1 : Rat) - (q11EdgeS005G035082P01LogY ^ 2))))) + ((q11EdgeS005G035082P01LogK : Rat) * L2.hi))) = N3.frac (-1298025556605) 1099511627776 := root129_rdn_cert (-1298025556605 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (36338819993268330563353131597492563735900283930389611170641211097583526270271139008554468009390240299990544381713182199963222399533309037565760025133056000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1298025556602 : Int)-1) * 36338819993268330563353131597492563735900283930389611170641211097583526270271139008554468009390240299990544381713182199963222399533309037565760025133056000000000000000000000 < (-42899698244631728543449443082510662854456358134312235854068880099911206772490465461305746560964401885858860302053201285400992440307693902788022364610621387869745532449498579 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-42899698244631728543449443082510662854456358134312235854068880099911206772490465461305746560964401885858860302053201285400992440307693902788022364610621387869745532449498579 : Int) * 1099511627776 ≤ (-1298025556602 : Int) * 36338819993268330563353131597492563735900283930389611170641211097583526270271139008554468009390240299990544381713182199963222399533309037565760025133056000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogP6) / ((1 : Rat) - (q11EdgeS005G035082P01LogY ^ 2))))) + ((q11EdgeS005G035082P01LogUp - q11EdgeS005G035082P01LogDown) / q11EdgeS005G035082P01LogDown)) + ((q11EdgeS005G035082P01LogK : Rat) * L2.lo))) = N3.frac (-1298025556602) 1099511627776 := root129_rup_cert (-1298025556602 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G035082P01LogPositive.lo = N3.frac (-1298025556605) (1099511627776) := by simp only [q11EdgeS005G035082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G035082P01LogPositive.hi = N3.frac (-649012778301) (549755813888) := by simp only [q11EdgeS005G035082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1298025556605 : Int) * 1099511627776 = (-1298025556605 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogP6) / ((1 : Rat) - (q11EdgeS005G035082P01LogY ^ 2))))) + ((q11EdgeS005G035082P01LogK : Rat) * L2.hi))) = q11EdgeS005G035082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1298025556602 : Int) * 549755813888 = (-649012778301 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P01LogY * q11EdgeS005G035082P01LogP6) / ((1 : Rat) - (q11EdgeS005G035082P01LogY ^ 2))))) + ((q11EdgeS005G035082P01LogUp - q11EdgeS005G035082P01LogDown) / q11EdgeS005G035082P01LogDown)) + ((q11EdgeS005G035082P01LogK : Rat) * L2.lo))) = q11EdgeS005G035082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G035082P01LogValue : QI := ⟨((-1298025556605 : Rat) / 1099511627776), ((-649012778301 : Rat) / 549755813888)⟩
theorem q11EdgeS005G035082P01LogValue_exact : logI q11EdgeS005G035082P01LogArgument = q11EdgeS005G035082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082P01LogArgument q11EdgeS005G035082P01LogK q11EdgeS005G035082P01LogPositive q11EdgeS005G035082P01LogValue q11EdgeS005G035082P01LogK_exact q11EdgeS005G035082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P01LogArgument = N3.frac (5079938206693442120087938902714496455809) (16541071402965270504064395345546006250000) := by simp only [q11EdgeS005G035082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (16541071402965270504064395345546006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 16541071402965270504064395345546006250000 < (5079938206693442120087938902714496455809 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P01LogPositive.lo = N3.frac (-1298025556605) (1099511627776) := by simp only [q11EdgeS005G035082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082P01LogPositive.hi = N3.frac (-649012778301) (549755813888) := by simp only [q11EdgeS005G035082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082P01LogValue.lo = N3.frac (-1298025556605) (1099511627776) := by simp only [q11EdgeS005G035082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082P01LogValue.hi = N3.frac (-649012778301) (549755813888) := by simp only [q11EdgeS005G035082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1298025556605 : Int) * 1099511627776 = (-1298025556605 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P01LogPositive.lo = q11EdgeS005G035082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-649012778301 : Int) * 549755813888 = (-649012778301 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082P01LogPositive.hi = q11EdgeS005G035082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082P01AtanMagnitude : Rat := ((63552385657019775553 : Rat) / 32265035006875000000)
def q11EdgeS005G035082P01AtanReduced : Rat := ((32265035006875000000 : Rat) / 63552385657019775553)
def q11EdgeS005G035082P01AtanRatio : Rat := ((977684356730224447 : Rat) / 159369806320914551106)
def q11EdgeS005G035082P01AtanDown : Rat := ((843145373 : Rat) / 137438953472)
def q11EdgeS005G035082P01AtanUp : Rat := ((6745162985 : Rat) / 1099511627776)
def q11EdgeS005G035082P01AtanIndex : Nat := 2
theorem q11EdgeS005G035082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082P01AtanArgument = q11EdgeS005G035082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082P01AtanArgument = N3.frac (-63552385657019775553) (32265035006875000000) := by simp only [q11EdgeS005G035082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (32265035006875000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-63552385657019775553 : Int) * 1 < (0 : Int) * 32265035006875000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G035082P01AtanArgument) = N3.frac (63552385657019775553) (32265035006875000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-63552385657019775553) (32265035006875000000))
  have hBridge8 : q11EdgeS005G035082P01AtanMagnitude = N3.frac (63552385657019775553) (32265035006875000000) := by simp only [q11EdgeS005G035082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32265035006875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32265035006875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (63552385657019775553 : Int) * 32265035006875000000 = (63552385657019775553 : Int) * 32265035006875000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G035082P01AtanArgument) = q11EdgeS005G035082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G035082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082P01AtanMagnitude = q11EdgeS005G035082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G035082P01AtanMagnitude = N3.frac (63552385657019775553) (32265035006875000000) := by simp only [q11EdgeS005G035082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (32265035006875000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 32265035006875000000 < (63552385657019775553 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (32265035006875000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (63552385657019775553 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (63552385657019775553 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 32265035006875000000 * (63552385657019775553 : Int) = (32265035006875000000 : Int) * 1 * (63552385657019775553 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082P01AtanMagnitude) = N3.frac (32265035006875000000) (63552385657019775553) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082P01AtanReduced = N3.frac (32265035006875000000) (63552385657019775553) := by simp only [q11EdgeS005G035082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (63552385657019775553 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (63552385657019775553 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (32265035006875000000 : Int) * 63552385657019775553 = (32265035006875000000 : Int) * 63552385657019775553 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082P01AtanMagnitude) = q11EdgeS005G035082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082P01AtanIndex_exact : atIdx q11EdgeS005G035082P01AtanReduced = q11EdgeS005G035082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G035082P01AtanReduced = N3.frac (32265035006875000000) (63552385657019775553) := by simp only [q11EdgeS005G035082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (63552385657019775553 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 63552385657019775553 ≤ (32265035006875000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (63552385657019775553 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 63552385657019775553 ≤ (32265035006875000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (63552385657019775553 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (32265035006875000000 : Int) * 8 < (5 : Int) * 63552385657019775553 := by decide +kernel
  have hBridge37 : q11EdgeS005G035082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G035082P01AtanIndex]
theorem q11EdgeS005G035082P01AtanRatio_exact : (q11EdgeS005G035082P01AtanReduced - (q11EdgeS005G035082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082P01AtanReduced * ((q11EdgeS005G035082P01AtanIndex : Rat) / 4)) = q11EdgeS005G035082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G035082P01AtanReduced = N3.frac (32265035006875000000) (63552385657019775553) := by simp only [q11EdgeS005G035082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G035082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G035082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G035082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (63552385657019775553 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (127104771314039551106 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((32265035006875000000 : Int) * 2 - (1 : Int) * 63552385657019775553) * (127104771314039551106 : Int) = (977684356730224447 : Int) * 63552385657019775553 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P01AtanReduced - ((q11EdgeS005G035082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (977684356730224447) (127104771314039551106) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (63552385657019775553 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (63552385657019775553 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32265035006875000000 : Int) * (1 : Int) * (63552385657019775553 : Int) = (16132517503437500000 : Int) * 63552385657019775553 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P01AtanReduced * ((q11EdgeS005G035082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (16132517503437500000) (63552385657019775553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (63552385657019775553 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63552385657019775553 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 63552385657019775553 + (16132517503437500000 : Int) * 1) * (63552385657019775553 : Int) = (79684903160457275553 : Int) * 1 * 63552385657019775553 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082P01AtanReduced * ((q11EdgeS005G035082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (79684903160457275553) (63552385657019775553) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (127104771314039551106 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (63552385657019775553 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (159369806320914551106 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (79684903160457275553 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (977684356730224447 : Int) * 63552385657019775553 * (159369806320914551106 : Int) = (977684356730224447 : Int) * 127104771314039551106 * (79684903160457275553 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082P01AtanReduced - ((q11EdgeS005G035082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P01AtanReduced * ((q11EdgeS005G035082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (977684356730224447) (159369806320914551106) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082P01AtanRatio = N3.frac (977684356730224447) (159369806320914551106) := by simp only [q11EdgeS005G035082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (159369806320914551106 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (159369806320914551106 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (977684356730224447 : Int) * 159369806320914551106 = (977684356730224447 : Int) * 159369806320914551106 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082P01AtanReduced - ((q11EdgeS005G035082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P01AtanReduced * ((q11EdgeS005G035082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082P01AtanDown_exact : rdn q11EdgeS005G035082P01AtanRatio = q11EdgeS005G035082P01AtanDown := by
  have hBridge1 : q11EdgeS005G035082P01AtanRatio = N3.frac (977684356730224447) (159369806320914551106) := by simp only [q11EdgeS005G035082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (159369806320914551106 : Nat) := by decide +kernel
  have hInt3 : (6745162984 : Int) * 159369806320914551106 ≤ (977684356730224447 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (977684356730224447 : Int) * 1099511627776 < ((6745162984 : Int)+1) * 159369806320914551106 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082P01AtanRatio) = N3.frac (6745162984) 1099511627776 := root129_rdn_cert (6745162984 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6745162984 : Int) * 137438953472 = (843145373 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082P01AtanRatio) = q11EdgeS005G035082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082P01AtanUp_exact : rup q11EdgeS005G035082P01AtanRatio = q11EdgeS005G035082P01AtanUp := by
  have hBridge1 : q11EdgeS005G035082P01AtanRatio = N3.frac (977684356730224447) (159369806320914551106) := by simp only [q11EdgeS005G035082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (159369806320914551106 : Nat) := by decide +kernel
  have hInt3 : ((6745162985 : Int)-1) * 159369806320914551106 < (977684356730224447 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (977684356730224447 : Int) * 1099511627776 ≤ (6745162985 : Int) * 159369806320914551106 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082P01AtanRatio) = N3.frac (6745162985) 1099511627776 := root129_rup_cert (6745162985 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P01AtanUp = N3.frac (6745162985) (1099511627776) := by simp only [q11EdgeS005G035082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6745162985 : Int) * 1099511627776 = (6745162985 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082P01AtanRatio) = q11EdgeS005G035082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082P01AtanH0 : Rat := ((1190414330988095493274328739932433283935494586405970203558144296081661016164128090613695030187547085129445583262731 : Rat) / (495 * 2 ^ 370))
def q11EdgeS005G035082P01AtanH1 : Rat := ((21006459168428223227695258813148853498433349538123373308422977163511176220350517458071586381 : Rat) / (495 * 2 ^ 296))
def q11EdgeS005G035082P01AtanH2 : Rat := ((667240743469633757057091113818010066178842495184179038325004990022171 : Rat) / (495 * 2 ^ 222))
def q11EdgeS005G035082P01AtanH3 : Rat := ((35323346438720760558444675755619737395039231855 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G035082P01AtanH4 : Rat := ((207777727199184287620463 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G035082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P01AtanP1 : Rat := ((710894120011309129 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G035082P01AtanP2 : Rat := ((505370449866653586616970856398738641 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G035082P01AtanP3 : Rat := ((359264881237674118413245292234591672307944730728353689 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G035082P01AtanP4 : Rat := ((255399291598423826143246344632349546763208433844226229475085895826526881 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G035082P01AtanP5 : Rat := ((181561854652373242808331295357158399968855606551706079115841570172327848406822474119196649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G035082P01AtanP6 : Rat := ((129071254890720088793517944040454947340398839245322711648573060305880512405302872603114276737717036279908721 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G035082P01AtanH6_exact : hsum (-q11EdgeS005G035082P01AtanDown ^ 2) 6 0 = q11EdgeS005G035082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge8 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (-710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082P01AtanH5_exact : hsum (-q11EdgeS005G035082P01AtanDown ^ 2) 5 1 = q11EdgeS005G035082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge8 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (-710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-710894120011309129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH6)) = q11EdgeS005G035082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P01AtanDown ^ 2) 5 0 q11EdgeS005G035082P01AtanH6 q11EdgeS005G035082P01AtanH5 q11EdgeS005G035082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3e81d01d5baa3c94 : q11EdgeS005G035082P01AtanH4 = N3.frac (207777727199184287620463) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanH4_exact : hsum (-q11EdgeS005G035082P01AtanDown ^ 2) 4 2 = q11EdgeS005G035082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge8 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (-710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P01AtanH4 = N3.frac (207777727199184287620463) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3e81d01d5baa3c94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-710894120011309129 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-710894120011309129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH5) = N3.frac (-710894120011309129) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-710894120011309129 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207777727199184287620463 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH5)) = N3.frac (207777727199184287620463) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207777727199184287620463 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207777727199184287620463 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH5)) = q11EdgeS005G035082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P01AtanDown ^ 2) 4 1 q11EdgeS005G035082P01AtanH5 q11EdgeS005G035082P01AtanH4 q11EdgeS005G035082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c8eb7885a282af4c : q11EdgeS005G035082P01AtanH3 = N3.frac (35323346438720760558444675755619737395039231855) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanH3_exact : hsum (-q11EdgeS005G035082P01AtanDown ^ 2) 3 3 = q11EdgeS005G035082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge8 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (-710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P01AtanH3 = N3.frac (35323346438720760558444675755619737395039231855) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c8eb7885a282af4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P01AtanH4 = N3.frac (207777727199184287620463) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3e81d01d5baa3c94
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-710894120011309129 : Int) * (207777727199184287620463 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-147707964535213963985998322181032919106727 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH4) = N3.frac (-147707964535213963985998322181032919106727) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-147707964535213963985998322181032919106727 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35323346438720760558444675755619737395039231855 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH4)) = N3.frac (35323346438720760558444675755619737395039231855) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35323346438720760558444675755619737395039231855 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35323346438720760558444675755619737395039231855 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH4)) = q11EdgeS005G035082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P01AtanDown ^ 2) 3 2 q11EdgeS005G035082P01AtanH4 q11EdgeS005G035082P01AtanH3 q11EdgeS005G035082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1834de5fb181480e : q11EdgeS005G035082P01AtanH2 = N3.frac (667240743469633757057091113818010066178842495184179038325004990022171) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanH2_exact : hsum (-q11EdgeS005G035082P01AtanDown ^ 2) 2 4 = q11EdgeS005G035082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge8 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (-710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P01AtanH2 = N3.frac (667240743469633757057091113818010066178842495184179038325004990022171) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1834de5fb181480e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P01AtanH3 = N3.frac (35323346438720760558444675755619737395039231855) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c8eb7885a282af4c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-710894120011309129 : Int) * (35323346438720760558444675755619737395039231855 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-3587308468915572183501917145158598735365854740026116461872729185 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH3) = N3.frac (-3587308468915572183501917145158598735365854740026116461872729185) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-3587308468915572183501917145158598735365854740026116461872729185 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (667240743469633757057091113818010066178842495184179038325004990022171 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH3)) = N3.frac (667240743469633757057091113818010066178842495184179038325004990022171) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (667240743469633757057091113818010066178842495184179038325004990022171 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (667240743469633757057091113818010066178842495184179038325004990022171 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH3)) = q11EdgeS005G035082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P01AtanDown ^ 2) 2 3 q11EdgeS005G035082P01AtanH3 q11EdgeS005G035082P01AtanH2 q11EdgeS005G035082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_197aaedafe99f6ee : q11EdgeS005G035082P01AtanH1 = N3.frac (21006459168428223227695258813148853498433349538123373308422977163511176220350517458071586381) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanH1_exact : hsum (-q11EdgeS005G035082P01AtanDown ^ 2) 1 5 = q11EdgeS005G035082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge8 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (-710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P01AtanH1 = N3.frac (21006459168428223227695258813148853498433349538123373308422977163511176220350517458071586381) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_197aaedafe99f6ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P01AtanH2 = N3.frac (667240743469633757057091113818010066178842495184179038325004990022171) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1834de5fb181480e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-710894120011309129 : Int) * (667240743469633757057091113818010066178842495184179038325004990022171 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-474337521164536948087348572858787409918271556594276262221220455880933458892324444699059 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH2) = N3.frac (-474337521164536948087348572858787409918271556594276262221220455880933458892324444699059) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-474337521164536948087348572858787409918271556594276262221220455880933458892324444699059 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (21006459168428223227695258813148853498433349538123373308422977163511176220350517458071586381 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH2)) = N3.frac (21006459168428223227695258813148853498433349538123373308422977163511176220350517458071586381) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (21006459168428223227695258813148853498433349538123373308422977163511176220350517458071586381 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (21006459168428223227695258813148853498433349538123373308422977163511176220350517458071586381 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH2)) = q11EdgeS005G035082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P01AtanDown ^ 2) 1 4 q11EdgeS005G035082P01AtanH2 q11EdgeS005G035082P01AtanH1 q11EdgeS005G035082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c9347b37527033f : q11EdgeS005G035082P01AtanH0 = N3.frac (1190414330988095493274328739932433283935494586405970203558144296081661016164128090613695030187547085129445583262731) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanH0_exact : hsum (-q11EdgeS005G035082P01AtanDown ^ 2) 0 6 = q11EdgeS005G035082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge8 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (-710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P01AtanH0 = N3.frac (1190414330988095493274328739932433283935494586405970203558144296081661016164128090613695030187547085129445583262731) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7c9347b37527033f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P01AtanH1 = N3.frac (21006459168428223227695258813148853498433349538123373308422977163511176220350517458071586381) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_197aaedafe99f6ee
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-710894120011309129 : Int) * (21006459168428223227695258813148853498433349538123373308422977163511176220350517458071586381 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-14933368305093278291184968145868500691383984678972505967351568585094485964637209184718113724475063381617372149 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH1) = N3.frac (-14933368305093278291184968145868500691383984678972505967351568585094485964637209184718113724475063381617372149) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-14933368305093278291184968145868500691383984678972505967351568585094485964637209184718113724475063381617372149 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1190414330988095493274328739932433283935494586405970203558144296081661016164128090613695030187547085129445583262731 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH1)) = N3.frac (1190414330988095493274328739932433283935494586405970203558144296081661016164128090613695030187547085129445583262731) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1190414330988095493274328739932433283935494586405970203558144296081661016164128090613695030187547085129445583262731 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1190414330988095493274328739932433283935494586405970203558144296081661016164128090613695030187547085129445583262731 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P01AtanDown ^ 2)) * q11EdgeS005G035082P01AtanH1)) = q11EdgeS005G035082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P01AtanDown ^ 2) 0 5 q11EdgeS005G035082P01AtanH1 q11EdgeS005G035082P01AtanH0 q11EdgeS005G035082P01AtanH1_exact hBridge33
theorem q11EdgeS005G035082P01AtanP0_exact : (q11EdgeS005G035082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G035082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b1f40cc043b09881 : q11EdgeS005G035082P01AtanP1 = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanP1_exact : (q11EdgeS005G035082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G035082P01AtanP1 = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b1f40cc043b09881
  have hBridge2 : q11EdgeS005G035082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge10 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (710894120011309129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P01AtanP0 * (q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (710894120011309129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (710894120011309129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P01AtanP0 * (q11EdgeS005G035082P01AtanDown ^ 2)) = q11EdgeS005G035082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P01AtanDown ^ 2) 0 q11EdgeS005G035082P01AtanP0 q11EdgeS005G035082P01AtanP1 q11EdgeS005G035082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d4d45321b7c08e66 : q11EdgeS005G035082P01AtanP2 = N3.frac (505370449866653586616970856398738641) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanP2_exact : (q11EdgeS005G035082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G035082P01AtanP2 = N3.frac (505370449866653586616970856398738641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d4d45321b7c08e66
  have hBridge2 : q11EdgeS005G035082P01AtanP1 = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b1f40cc043b09881
  have hBridge3 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge10 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (710894120011309129 : Int) * (710894120011309129 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (505370449866653586616970856398738641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P01AtanP1 * (q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (505370449866653586616970856398738641) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505370449866653586616970856398738641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (505370449866653586616970856398738641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P01AtanP1 * (q11EdgeS005G035082P01AtanDown ^ 2)) = q11EdgeS005G035082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P01AtanDown ^ 2) 1 q11EdgeS005G035082P01AtanP1 q11EdgeS005G035082P01AtanP2 q11EdgeS005G035082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_84799bdd284769bf : q11EdgeS005G035082P01AtanP3 = N3.frac (359264881237674118413245292234591672307944730728353689) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanP3_exact : (q11EdgeS005G035082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G035082P01AtanP3 = N3.frac (359264881237674118413245292234591672307944730728353689) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_84799bdd284769bf
  have hBridge2 : q11EdgeS005G035082P01AtanP2 = N3.frac (505370449866653586616970856398738641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d4d45321b7c08e66
  have hBridge3 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge10 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (505370449866653586616970856398738641 : Int) * (710894120011309129 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (359264881237674118413245292234591672307944730728353689 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P01AtanP2 * (q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (359264881237674118413245292234591672307944730728353689) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (359264881237674118413245292234591672307944730728353689 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (359264881237674118413245292234591672307944730728353689 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P01AtanP2 * (q11EdgeS005G035082P01AtanDown ^ 2)) = q11EdgeS005G035082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P01AtanDown ^ 2) 2 q11EdgeS005G035082P01AtanP2 q11EdgeS005G035082P01AtanP3 q11EdgeS005G035082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c39f7da3c95e7474 : q11EdgeS005G035082P01AtanP4 = N3.frac (255399291598423826143246344632349546763208433844226229475085895826526881) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanP4_exact : (q11EdgeS005G035082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G035082P01AtanP4 = N3.frac (255399291598423826143246344632349546763208433844226229475085895826526881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c39f7da3c95e7474
  have hBridge2 : q11EdgeS005G035082P01AtanP3 = N3.frac (359264881237674118413245292234591672307944730728353689) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_84799bdd284769bf
  have hBridge3 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge10 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (359264881237674118413245292234591672307944730728353689 : Int) * (710894120011309129 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (255399291598423826143246344632349546763208433844226229475085895826526881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P01AtanP3 * (q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (255399291598423826143246344632349546763208433844226229475085895826526881) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255399291598423826143246344632349546763208433844226229475085895826526881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (255399291598423826143246344632349546763208433844226229475085895826526881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P01AtanP3 * (q11EdgeS005G035082P01AtanDown ^ 2)) = q11EdgeS005G035082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P01AtanDown ^ 2) 3 q11EdgeS005G035082P01AtanP3 q11EdgeS005G035082P01AtanP4 q11EdgeS005G035082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3b05f62f1e6b0193 : q11EdgeS005G035082P01AtanP5 = N3.frac (181561854652373242808331295357158399968855606551706079115841570172327848406822474119196649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanP5_exact : (q11EdgeS005G035082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G035082P01AtanP5 = N3.frac (181561854652373242808331295357158399968855606551706079115841570172327848406822474119196649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3b05f62f1e6b0193
  have hBridge2 : q11EdgeS005G035082P01AtanP4 = N3.frac (255399291598423826143246344632349546763208433844226229475085895826526881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c39f7da3c95e7474
  have hBridge3 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge10 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255399291598423826143246344632349546763208433844226229475085895826526881 : Int) * (710894120011309129 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (181561854652373242808331295357158399968855606551706079115841570172327848406822474119196649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P01AtanP4 * (q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (181561854652373242808331295357158399968855606551706079115841570172327848406822474119196649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181561854652373242808331295357158399968855606551706079115841570172327848406822474119196649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (181561854652373242808331295357158399968855606551706079115841570172327848406822474119196649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P01AtanP4 * (q11EdgeS005G035082P01AtanDown ^ 2)) = q11EdgeS005G035082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P01AtanDown ^ 2) 4 q11EdgeS005G035082P01AtanP4 q11EdgeS005G035082P01AtanP5 q11EdgeS005G035082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_40a6a278092a44a4 : q11EdgeS005G035082P01AtanP6 = N3.frac (129071254890720088793517944040454947340398839245322711648573060305880512405302872603114276737717036279908721) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanP6_exact : (q11EdgeS005G035082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G035082P01AtanP6 = N3.frac (129071254890720088793517944040454947340398839245322711648573060305880512405302872603114276737717036279908721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_40a6a278092a44a4
  have hBridge2 : q11EdgeS005G035082P01AtanP5 = N3.frac (181561854652373242808331295357158399968855606551706079115841570172327848406822474119196649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3b05f62f1e6b0193
  have hBridge3 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (843145373 : Int) * (843145373 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (710894120011309129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P01AtanDown ^ 2) = (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanDown) := pow_two q11EdgeS005G035082P01AtanDown
  have hBridge10 : (q11EdgeS005G035082P01AtanDown ^ 2) = N3.frac (710894120011309129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181561854652373242808331295357158399968855606551706079115841570172327848406822474119196649 : Int) * (710894120011309129 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (129071254890720088793517944040454947340398839245322711648573060305880512405302872603114276737717036279908721 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P01AtanP5 * (q11EdgeS005G035082P01AtanDown ^ 2)) = N3.frac (129071254890720088793517944040454947340398839245322711648573060305880512405302872603114276737717036279908721) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129071254890720088793517944040454947340398839245322711648573060305880512405302872603114276737717036279908721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (129071254890720088793517944040454947340398839245322711648573060305880512405302872603114276737717036279908721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P01AtanP5 * (q11EdgeS005G035082P01AtanDown ^ 2)) = q11EdgeS005G035082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P01AtanDown ^ 2) 5 q11EdgeS005G035082P01AtanP5 q11EdgeS005G035082P01AtanP6 q11EdgeS005G035082P01AtanP5_exact hBridge19
def q11EdgeS005G035082P01AtanSeries : QI := ⟨((246469758210511886298740592208927605687657476961418116166046422334894454635992033969607038213749316936948642231875384609884408606319223144832562461 : Rat) / (6435 * 2 ^ 481)), ((246469758247052567477195516853265949845707200788322276851055952409442962482784464086744943695577962376212580756806556835630608096476043357659073251 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS005G035082P01AtanShifted : QI := ⟨((1800002590357963339227532195649012250752882150185559495203359676440919838611683118654854278086461455507049240993227186684641181041919044714507628109157259230718093 : Rat) / (613689422607421875 * 2 ^ 481)), ((360000518072289626029150387274465405705079506212312212819358344059138990277847140473439049429861700070720842882318500880144429828945205035306671767403970008525591 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS005G035082P01AtanPositive : QI := ⟨((843722111053223991089229894036052636644051964725256855616076835476225885006495631062331744989479687512286279794422746451844672674200952933003689552103164611581161 : Rat) / (122737884521484375 * 2 ^ 481)), ((4218610555269604746383527051557267736468220549592883977369221255346974302286595790136355181012909277655516517819340258733099175435304523541133579469801048105146227 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS005G035082P01AtanValue : QI := ⟨((-1210577810523 : Rat) / 1099511627776), ((-1210577810521 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9b56215d98551090 : q11EdgeS005G035082P01AtanSeries.lo = N3.frac (246469758210511886298740592208927605687657476961418116166046422334894454635992033969607038213749316936948642231875384609884408606319223144832562461) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1e78d8e9645cb3c : q11EdgeS005G035082P01AtanSeries.hi = N3.frac (246469758247052567477195516853265949845707200788322276851055952409442962482784464086744943695577962376212580756806556835630608096476043357659073251) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanSeries_exact : atser q11EdgeS005G035082P01AtanRatio = q11EdgeS005G035082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082P01AtanRatio q11EdgeS005G035082P01AtanDown q11EdgeS005G035082P01AtanUp q11EdgeS005G035082P01AtanH0 q11EdgeS005G035082P01AtanP6 q11EdgeS005G035082P01AtanSeries
    q11EdgeS005G035082P01AtanDown_exact q11EdgeS005G035082P01AtanUp_exact q11EdgeS005G035082P01AtanH0_exact q11EdgeS005G035082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P01AtanDown = N3.frac (843145373) (137438953472) := by simp only [q11EdgeS005G035082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P01AtanUp = N3.frac (6745162985) (1099511627776) := by simp only [q11EdgeS005G035082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P01AtanH0 = N3.frac (1190414330988095493274328739932433283935494586405970203558144296081661016164128090613695030187547085129445583262731) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7c9347b37527033f
  have hBridge7 : q11EdgeS005G035082P01AtanP6 = N3.frac (129071254890720088793517944040454947340398839245322711648573060305880512405302872603114276737717036279908721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_40a6a278092a44a4
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (843145373 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G035082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (843145373 : Int) * (1190414330988095493274328739932433283935494586405970203558144296081661016164128090613695030187547085129445583262731 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (1003692335125503233236402896754951455981407490994742476705917499707594515933262808180261695135725647046529149583257885993663 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanH0) = N3.frac (1003692335125503233236402896754951455981407490994742476705917499707594515933262808180261695135725647046529149583257885993663) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (843145373 : Int) * (129071254890720088793517944040454947340398839245322711648573060305880512405302872603114276737717036279908721 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (108825831348414263504403806910182513665015937284264656218307577849353118725400217698924267821647653722678170973497933 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanP6) = N3.frac (108825831348414263504403806910182513665015937284264656218307577849353118725400217698924267821647653722678170973497933) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (108825831348414263504403806910182513665015937284264656218307577849353118725400217698924267821647653722678170973497933 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (108825831348414263504403806910182513665015937284264656218307577849353118725400217698924267821647653722678170973497933 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanP6) / (13 : Rat)) = N3.frac (108825831348414263504403806910182513665015937284264656218307577849353118725400217698924267821647653722678170973497933) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((1003692335125503233236402896754951455981407490994742476705917499707594515933262808180261695135725647046529149583257885993663 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (108825831348414263504403806910182513665015937284264656218307577849353118725400217698924267821647653722678170973497933 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (246469758210511886298740592208927605687657476961418116166046422334894454635992033969607038213749316936948642231875384609884408606319223144832562461 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanH0) - ((q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanP6) / (13 : Rat))) = N3.frac (246469758210511886298740592208927605687657476961418116166046422334894454635992033969607038213749316936948642231875384609884408606319223144832562461) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((1003692335125503233236402896754951455981407490994742476705917499707594515933262808180261695135725647046529149583257885993663 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (108825831348414263504403806910182513665015937284264656218307577849353118725400217698924267821647653722678170973497933 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (246469758210511886298740592316665178722587597830777885007127110863260232547414043625731540284608904475094857753810409753315585791770612408595516131 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanH0) + ((q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanP6) / (13 : Rat))) = N3.frac (246469758210511886298740592316665178722587597830777885007127110863260232547414043625731540284608904475094857753810409753315585791770612408595516131) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((6745162985 : Int) * 137438953472 - (843145373 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082P01AtanUp - q11EdgeS005G035082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((246469758210511886298740592316665178722587597830777885007127110863260232547414043625731540284608904475094857753810409753315585791770612408595516131 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (246469758247052567477195516853265949845707200788322276851055952409442962482784464086744943695577962376212580756806556835630608096476043357659073251 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanH0) + ((q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P01AtanUp - q11EdgeS005G035082P01AtanDown)) = N3.frac (246469758247052567477195516853265949845707200788322276851055952409442962482784464086744943695577962376212580756806556835630608096476043357659073251) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G035082P01AtanSeries.lo = N3.frac (246469758210511886298740592208927605687657476961418116166046422334894454635992033969607038213749316936948642231875384609884408606319223144832562461) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9b56215d98551090
  have hBridge52 : q11EdgeS005G035082P01AtanSeries.hi = N3.frac (246469758247052567477195516853265949845707200788322276851055952409442962482784464086744943695577962376212580756806556835630608096476043357659073251) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f1e78d8e9645cb3c
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (246469758210511886298740592208927605687657476961418116166046422334894454635992033969607038213749316936948642231875384609884408606319223144832562461 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (246469758210511886298740592208927605687657476961418116166046422334894454635992033969607038213749316936948642231875384609884408606319223144832562461 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanH0) - ((q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanP6) / (13 : Rat))) = q11EdgeS005G035082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (246469758247052567477195516853265949845707200788322276851055952409442962482784464086744943695577962376212580756806556835630608096476043357659073251 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (246469758247052567477195516853265949845707200788322276851055952409442962482784464086744943695577962376212580756806556835630608096476043357659073251 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanH0) + ((q11EdgeS005G035082P01AtanDown * q11EdgeS005G035082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P01AtanUp - q11EdgeS005G035082P01AtanDown)) = q11EdgeS005G035082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ed3bc6ae3f9ac43c : q11EdgeS005G035082P01AtanShifted.lo = N3.frac (1800002590357963339227532195649012250752882150185559495203359676440919838611683118654854278086461455507049240993227186684641181041919044714507628109157259230718093) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63413586264ed3a6 : q11EdgeS005G035082P01AtanShifted.hi = N3.frac (360000518072289626029150387274465405705079506212312212819358344059138990277847140473439049429861700070720842882318500880144429828945205035306671767403970008525591) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanShifted_exact : atanS q11EdgeS005G035082P01AtanReduced = q11EdgeS005G035082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082P01AtanReduced q11EdgeS005G035082P01AtanRatio q11EdgeS005G035082P01AtanIndex q11EdgeS005G035082P01AtanSeries q11EdgeS005G035082P01AtanShifted
    q11EdgeS005G035082P01AtanIndex_exact q11EdgeS005G035082P01AtanRatio_exact q11EdgeS005G035082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P01AtanSeries.lo = N3.frac (246469758210511886298740592208927605687657476961418116166046422334894454635992033969607038213749316936948642231875384609884408606319223144832562461) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9b56215d98551090
  have hBridge9 : q11EdgeS005G035082P01AtanSeries.hi = N3.frac (246469758247052567477195516853265949845707200788322276851055952409442962482784464086744943695577962376212580756806556835630608096476043357659073251) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f1e78d8e9645cb3c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (246469758210511886298740592208927605687657476961418116166046422334894454635992033969607038213749316936948642231875384609884408606319223144832562461 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (1800002590357963339227532195649012250752882150185559495203359676440919838611683118654854278086461455507049240993227186684641181041919044714507628109157259230718093 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G035082P01AtanSeries.lo) = N3.frac (1800002590357963339227532195649012250752882150185559495203359676440919838611683118654854278086461455507049240993227186684641181041919044714507628109157259230718093) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (246469758247052567477195516853265949845707200788322276851055952409442962482784464086744943695577962376212580756806556835630608096476043357659073251 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (360000518072289626029150387274465405705079506212312212819358344059138990277847140473439049429861700070720842882318500880144429828945205035306671767403970008525591 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G035082P01AtanSeries.hi) = N3.frac (360000518072289626029150387274465405705079506212312212819358344059138990277847140473439049429861700070720842882318500880144429828945205035306671767403970008525591) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G035082P01AtanShifted.lo = N3.frac (1800002590357963339227532195649012250752882150185559495203359676440919838611683118654854278086461455507049240993227186684641181041919044714507628109157259230718093) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ed3bc6ae3f9ac43c
  have hBridge21 : q11EdgeS005G035082P01AtanShifted.hi = N3.frac (360000518072289626029150387274465405705079506212312212819358344059138990277847140473439049429861700070720842882318500880144429828945205035306671767403970008525591) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_63413586264ed3a6
  have hInt22 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1800002590357963339227532195649012250752882150185559495203359676440919838611683118654854278086461455507049240993227186684641181041919044714507628109157259230718093 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (1800002590357963339227532195649012250752882150185559495203359676440919838611683118654854278086461455507049240993227186684641181041919044714507628109157259230718093 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G035082P01AtanSeries.lo) = q11EdgeS005G035082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (360000518072289626029150387274465405705079506212312212819358344059138990277847140473439049429861700070720842882318500880144429828945205035306671767403970008525591 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (360000518072289626029150387274465405705079506212312212819358344059138990277847140473439049429861700070720842882318500880144429828945205035306671767403970008525591 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G035082P01AtanSeries.hi) = q11EdgeS005G035082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G035082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_93e37bd80b502dad : q11EdgeS005G035082P01AtanPositive.lo = N3.frac (843722111053223991089229894036052636644051964725256855616076835476225885006495631062331744989479687512286279794422746451844672674200952933003689552103164611581161) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5029f29919195d32 : q11EdgeS005G035082P01AtanPositive.hi = N3.frac (4218610555269604746383527051557267736468220549592883977369221255346974302286595790136355181012909277655516517819340258733099175435304523541133579469801048105146227) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G035082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P01AtanPositive_exact : atanP q11EdgeS005G035082P01AtanMagnitude = q11EdgeS005G035082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082P01AtanMagnitude q11EdgeS005G035082P01AtanReduced q11EdgeS005G035082P01AtanShifted q11EdgeS005G035082P01AtanPositive
    q11EdgeS005G035082P01AtanReduced_exact q11EdgeS005G035082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P01AtanMagnitude = N3.frac (63552385657019775553) (32265035006875000000) := by simp only [q11EdgeS005G035082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (32265035006875000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 32265035006875000000 < (63552385657019775553 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082P01AtanShifted.lo = N3.frac (1800002590357963339227532195649012250752882150185559495203359676440919838611683118654854278086461455507049240993227186684641181041919044714507628109157259230718093) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ed3bc6ae3f9ac43c
  have hBridge24 : q11EdgeS005G035082P01AtanShifted.hi = N3.frac (360000518072289626029150387274465405705079506212312212819358344059138990277847140473439049429861700070720842882318500880144429828945205035306671767403970008525591) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_63413586264ed3a6
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) - (360000518072289626029150387274465405705079506212312212819358344059138990277847140473439049429861700070720842882318500880144429828945205035306671767403970008525591 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (843722111053223991089229894036052636644051964725256855616076835476225885006495631062331744989479687512286279794422746451844672674200952933003689552103164611581161 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P01AtanShifted.hi) = N3.frac (843722111053223991089229894036052636644051964725256855616076835476225885006495631062331744989479687512286279794422746451844672674200952933003689552103164611581161) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (1800002590357963339227532195649012250752882150185559495203359676440919838611683118654854278086461455507049240993227186684641181041919044714507628109157259230718093 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (4218610555269604746383527051557267736468220549592883977369221255346974302286595790136355181012909277655516517819340258733099175435304523541133579469801048105146227 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P01AtanShifted.lo) = N3.frac (4218610555269604746383527051557267736468220549592883977369221255346974302286595790136355181012909277655516517819340258733099175435304523541133579469801048105146227) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082P01AtanPositive.lo = N3.frac (843722111053223991089229894036052636644051964725256855616076835476225885006495631062331744989479687512286279794422746451844672674200952933003689552103164611581161) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_93e37bd80b502dad
  have hBridge46 : q11EdgeS005G035082P01AtanPositive.hi = N3.frac (4218610555269604746383527051557267736468220549592883977369221255346974302286595790136355181012909277655516517819340258733099175435304523541133579469801048105146227) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5029f29919195d32
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (843722111053223991089229894036052636644051964725256855616076835476225885006495631062331744989479687512286279794422746451844672674200952933003689552103164611581161 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (843722111053223991089229894036052636644051964725256855616076835476225885006495631062331744989479687512286279794422746451844672674200952933003689552103164611581161 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P01AtanShifted.hi) = q11EdgeS005G035082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (4218610555269604746383527051557267736468220549592883977369221255346974302286595790136355181012909277655516517819340258733099175435304523541133579469801048105146227 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (4218610555269604746383527051557267736468220549592883977369221255346974302286595790136355181012909277655516517819340258733099175435304523541133579469801048105146227 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P01AtanShifted.lo) = q11EdgeS005G035082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082P01AtanValue_exact : atanI q11EdgeS005G035082P01AtanArgument = q11EdgeS005G035082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082P01AtanArgument q11EdgeS005G035082P01AtanMagnitude q11EdgeS005G035082P01AtanPositive q11EdgeS005G035082P01AtanValue
    q11EdgeS005G035082P01AtanMagnitude_exact q11EdgeS005G035082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P01AtanArgument = N3.frac (-63552385657019775553) (32265035006875000000) := by simp only [q11EdgeS005G035082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (32265035006875000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-63552385657019775553 : Int) * 1 < (0 : Int) * 32265035006875000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G035082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P01AtanPositive.lo = N3.frac (843722111053223991089229894036052636644051964725256855616076835476225885006495631062331744989479687512286279794422746451844672674200952933003689552103164611581161) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_93e37bd80b502dad
  have hBridge10 : q11EdgeS005G035082P01AtanPositive.hi = N3.frac (4218610555269604746383527051557267736468220549592883977369221255346974302286595790136355181012909277655516517819340258733099175435304523541133579469801048105146227) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5029f29919195d32
  have hBridge11 : (-q11EdgeS005G035082P01AtanPositive.hi) = N3.frac (-4218610555269604746383527051557267736468220549592883977369221255346974302286595790136355181012909277655516517819340258733099175435304523541133579469801048105146227) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4218610555269604746383527051557267736468220549592883977369221255346974302286595790136355181012909277655516517819340258733099175435304523541133579469801048105146227) (((613689422607421875 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-1210577810523 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) ≤ (-4218610555269604746383527051557267736468220549592883977369221255346974302286595790136355181012909277655516517819340258733099175435304523541133579469801048105146227 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 959166034929963975829028702116317013147819405538935247328367002447407808750485270920781907273651010872965266829785062128920007338437535202170563039791548725198848 rfl
  have hInt14 : (-4218610555269604746383527051557267736468220549592883977369221255346974302286595790136355181012909277655516517819340258733099175435304523541133579469801048105146227 : Int) * 1099511627776 < ((-1210577810523 : Int)+1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2872402095807991119260040316003309065933187416675017647984643220023689591782273778585247178498590740686003525468770620688960188946089311863941436960208451274801151 rfl
  have hBridge15 : (rdn (-q11EdgeS005G035082P01AtanPositive.hi)) = N3.frac (-1210577810523) 1099511627776 := root129_rdn_cert (-1210577810523 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G035082P01AtanPositive.lo) = N3.frac (-843722111053223991089229894036052636644051964725256855616076835476225885006495631062331744989479687512286279794422746451844672674200952933003689552103164611581161) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (843722111053223991089229894036052636644051964725256855616076835476225885006495631062331744989479687512286279794422746451844672674200952933003689552103164611581161) (((122737884521484375 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((-1210577810521 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (-843722111053223991089229894036052636644051964725256855616076835476225885006495631062331744989479687512286279794422746451844672674200952933003689552103164611581161 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 191833212041417252260027912125131298824303791237269506460976140152421654581374207020609021264436654505290252165756208360625294107112696199377913639518887754072063 rfl
  have hInt19 : (-843722111053223991089229894036052636644051964725256855616076835476225885006495631062331744989479687512286279794422746451844672674200952933003689552103164611581161 : Int) * 1099511627776 ≤ (-1210577810521 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 574480414106173766757785891498793916991897573205521072601625904341797825525177602880596795890011695806503506293954928202950745149792673213844486360481112245927936 rfl
  have hBridge20 : (rup (-q11EdgeS005G035082P01AtanPositive.lo)) = N3.frac (-1210577810521) 1099511627776 := root129_rup_cert (-1210577810521 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P01AtanValue.lo = N3.frac (-1210577810523) (1099511627776) := by simp only [q11EdgeS005G035082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G035082P01AtanValue.hi = N3.frac (-1210577810521) (1099511627776) := by simp only [q11EdgeS005G035082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1210577810523 : Int) * 1099511627776 = (-1210577810523 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G035082P01AtanPositive.hi)) = q11EdgeS005G035082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1210577810521 : Int) * 1099511627776 = (-1210577810521 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G035082P01AtanPositive.lo)) = q11EdgeS005G035082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G035082P01 : EV := ⟨⟨((8754955287 : Rat) / 17179869184), ((280158569185 : Rat) / 549755813888)⟩, ⟨((-1298025556605 : Rat) / 2199023255552), ((-649012778301 : Rat) / 1099511627776)⟩, ⟨((-1210577810523 : Rat) / 1099511627776), ((-1210577810521 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G035082P01AtU_exact : edge q11EdgeS005G035082P01U q11EdgeS005G035082Y = q11EdgeS005G035082P01 := by
  refine q11Edge082_exact q11EdgeS005G035082P01U q11EdgeS005G035082Y q11EdgeS005G035082P01LogArgument q11EdgeS005G035082P01AtanArgument q11EdgeS005G035082P01LogValue q11EdgeS005G035082P01AtanValue q11EdgeS005G035082P01
    q11EdgeS005G035082P01LogArgument_exact q11EdgeS005G035082P01AtanArgument_exact q11EdgeS005G035082P01LogValue_exact q11EdgeS005G035082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P01U = N3.frac (-63552385657019775553) (128612096643221202500) := by simp only [q11EdgeS005G035082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (128612096643221202500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-63552385657019775553 : Int) * 1 < (0 : Int) * 128612096643221202500 := by decide +kernel
  have hBridge19 : q11EdgeS005G035082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082P01LogValue.lo = N3.frac (-1298025556605) (1099511627776) := by simp only [q11EdgeS005G035082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082P01LogValue.hi = N3.frac (-649012778301) (549755813888) := by simp only [q11EdgeS005G035082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1298025556605 : Int) * (2199023255552 : Int) = (-1298025556605 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.lo) = N3.frac (-1298025556605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-649012778301 : Int) * (1099511627776 : Int) = (-649012778301 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.hi) = N3.frac (-649012778301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082P01AtanValue.lo = N3.frac (-1210577810523) (1099511627776) := by simp only [q11EdgeS005G035082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082P01AtanValue.hi = N3.frac (-1210577810521) (1099511627776) := by simp only [q11EdgeS005G035082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-649012778301 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1748524406077 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1748524406077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-63552385657019775553 : Int) * (-1748524406077 : Int) * (141410495731872369876811120640000 : Int) = (111122897385716956474653169235581 : Int) * 128612096643221202500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.hi) - (1 : Rat))) = N3.frac (111122897385716956474653169235581) (141410495731872369876811120640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (-1210577810523 : Int) * (3535262393296809246920278016 : Int) = (-976483385876767143808640625 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082P01AtanValue.lo) = N3.frac (-976483385876767143808640625) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (141410495731872369876811120640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((111122897385716956474653169235581 : Int) * 3535262393296809246920278016 + (-976483385876767143808640625 : Int) * 141410495731872369876811120640000) * (141410495731872369876811120640000 : Int) = (72063561950646270722307544235581 : Int) * 141410495731872369876811120640000 * 3535262393296809246920278016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P01AtanValue.lo)) = N3.frac (72063561950646270722307544235581) (141410495731872369876811120640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1298025556605 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3497048812157 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.lo) - (1 : Rat)) = N3.frac (-3497048812157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-63552385657019775553 : Int) * (-3497048812157 : Int) * (282820991463744739753622241280000 : Int) = (222245794771624570106277397797821 : Int) * 128612096643221202500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.lo) - (1 : Rat))) = N3.frac (222245794771624570106277397797821) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (-1210577810521 : Int) * (3535262393296809246920278016 : Int) = (-976483385875153892058296875 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082P01AtanValue.hi) = N3.frac (-976483385875153892058296875) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((222245794771624570106277397797821 : Int) * 3535262393296809246920278016 + (-976483385875153892058296875 : Int) * 282820991463744739753622241280000) * (282820991463744739753622241280000 : Int) = (144127123901612258741613647797821 : Int) * 282820991463744739753622241280000 * 3535262393296809246920278016 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P01AtanValue.hi)) = N3.frac (144127123901612258741613647797821) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (141410495731872369876811120640000 : Nat) := by decide +kernel
  have hInt79 : (560317138368 : Int) * 141410495731872369876811120640000 ≤ (72063561950646270722307544235581 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (72063561950646270722307544235581 : Int) * 1099511627776 < ((560317138368 : Int)+1) * 141410495731872369876811120640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P01AtanValue.lo))) = N3.frac (560317138368) 1099511627776 := root129_rdn_cert (560317138368 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (282820991463744739753622241280000 : Nat) := by decide +kernel
  have hInt83 : ((560317138370 : Int)-1) * 282820991463744739753622241280000 < (144127123901612258741613647797821 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (144127123901612258741613647797821 : Int) * 1099511627776 ≤ (560317138370 : Int) * 282820991463744739753622241280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P01AtanValue.hi))) = N3.frac (560317138370) 1099511627776 := root129_rup_cert (560317138370 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082P01.g.lo = N3.frac (8754955287) (17179869184) := by simp only [q11EdgeS005G035082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (560317138368 : Int) * 17179869184 = (8754955287 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P01AtanValue.lo))) = q11EdgeS005G035082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082P01.g.hi = N3.frac (280158569185) (549755813888) := by simp only [q11EdgeS005G035082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (560317138370 : Int) * 549755813888 = (280158569185 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P01AtanValue.hi))) = q11EdgeS005G035082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082P01.l.lo = N3.frac (-1298025556605) (2199023255552) := by simp only [q11EdgeS005G035082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1298025556605 : Int) * 2199023255552 = (-1298025556605 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.lo) = q11EdgeS005G035082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082P01.l.hi = N3.frac (-649012778301) (1099511627776) := by simp only [q11EdgeS005G035082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-649012778301 : Int) * 1099511627776 = (-649012778301 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P01LogValue.hi) = q11EdgeS005G035082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082P01.a.lo = N3.frac (-1210577810523) (1099511627776) := by simp only [q11EdgeS005G035082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1210577810523 : Int) * 1099511627776 = (-1210577810523 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082P01AtanValue.lo = q11EdgeS005G035082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082P01.a.hi = N3.frac (-1210577810521) (1099511627776) := by simp only [q11EdgeS005G035082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1210577810521 : Int) * 1099511627776 = (-1210577810521 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082P01AtanValue.hi = q11EdgeS005G035082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082P01_exact : edge (q11EdgeS005G035082X - pinnedEdge 1) q11EdgeS005G035082Y = q11EdgeS005G035082P01 := by
  rw [q11EdgeS005G035082P01U_exact]
  exact q11EdgeS005G035082P01AtU_exact

end Li2Lean.P0.Q11Data
end
