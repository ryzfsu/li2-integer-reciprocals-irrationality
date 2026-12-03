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

def q11EdgeS005G035082P05U : Rat := ((-127858433978630376803 : Rat) / 128612096643221202500)
def q11EdgeS005G035082P05LogArgument : Rat := ((17388811623462652117476939424581760500809 : Rat) / 16541071402965270504064395345546006250000)
def q11EdgeS005G035082P05AtanArgument : Rat := ((-127858433978630376803 : Rat) / 32265035006875000000)
theorem q11EdgeS005G035082P05U_exact : q11EdgeS005G035082X - pinnedEdge 5 = q11EdgeS005G035082P05U := by
  have hBridge1 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-30645698831623649231 : Int) * 32 - (28 : Int) * 257224193286442405000) * (128612096643221202500 : Int) = (-127858433978630376803 : Int) * 257224193286442405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082X - pinnedEdge 5) = N3.frac (-127858433978630376803) (128612096643221202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082P05U = N3.frac (-127858433978630376803) (128612096643221202500) := by simp only [q11EdgeS005G035082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-127858433978630376803 : Int) * 128612096643221202500 = (-127858433978630376803 : Int) * 128612096643221202500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G035082X - pinnedEdge 5) = q11EdgeS005G035082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G035082P05LogArgument_exact : q11EdgeS005G035082P05U ^ 2 + q11EdgeS005G035082Y ^ 2 = q11EdgeS005G035082P05LogArgument := by
  have hBridge1 : q11EdgeS005G035082P05U = N3.frac (-127858433978630376803) (128612096643221202500) := by simp only [q11EdgeS005G035082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-127858433978630376803 : Int) * (-127858433978630376803 : Int) * (16541071402965270504064395345546006250000 : Int) = (16347779139467782886179673799581760500809 : Int) * 128612096643221202500 * 128612096643221202500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P05U * q11EdgeS005G035082P05U) = N3.frac (16347779139467782886179673799581760500809) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05U ^ 2) = (q11EdgeS005G035082P05U * q11EdgeS005G035082P05U) := pow_two q11EdgeS005G035082P05U
  have hBridge8 : (q11EdgeS005G035082P05U ^ 2) = N3.frac (16347779139467782886179673799581760500809) (16541071402965270504064395345546006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16347779139467782886179673799581760500809 : Int) * 2646571424474443280650303255287361 + (166565197439179077007562500000000 : Int) * 16541071402965270504064395345546006250000) * (16541071402965270504064395345546006250000 : Int) = (17388811623462652117476939424581760500809 : Int) * 16541071402965270504064395345546006250000 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G035082P05U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = N3.frac (17388811623462652117476939424581760500809) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082P05LogArgument = N3.frac (17388811623462652117476939424581760500809) (16541071402965270504064395345546006250000) := by simp only [q11EdgeS005G035082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17388811623462652117476939424581760500809 : Int) * 16541071402965270504064395345546006250000 = (17388811623462652117476939424581760500809 : Int) * 16541071402965270504064395345546006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G035082P05U ^ 2) + (q11EdgeS005G035082Y ^ 2)) = q11EdgeS005G035082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G035082P05AtanArgument_exact : q11EdgeS005G035082P05U / q11EdgeS005G035082Y = q11EdgeS005G035082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G035082P05U = N3.frac (-127858433978630376803) (128612096643221202500) := by simp only [q11EdgeS005G035082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32265035006875000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (12906014002750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-127858433978630376803 : Int) * 51444838657288481 * (32265035006875000000 : Int) = (-127858433978630376803 : Int) * 128612096643221202500 * (12906014002750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P05U / q11EdgeS005G035082Y) = N3.frac (-127858433978630376803) (32265035006875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G035082P05AtanArgument = N3.frac (-127858433978630376803) (32265035006875000000) := by simp only [q11EdgeS005G035082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (32265035006875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (32265035006875000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-127858433978630376803 : Int) * 32265035006875000000 = (-127858433978630376803 : Int) * 32265035006875000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P05U / q11EdgeS005G035082Y) = q11EdgeS005G035082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G035082P05LogK : Int := 0
def q11EdgeS005G035082P05LogDown : Rat := ((577931142047 : Rat) / 549755813888)
def q11EdgeS005G035082P05LogUp : Rat := ((1155862284095 : Rat) / 1099511627776)
def q11EdgeS005G035082P05LogY : Rat := ((28175328159 : Rat) / 1127686955935)
theorem q11EdgeS005G035082P05LogK_exact : logRed q11EdgeS005G035082P05LogArgument = q11EdgeS005G035082P05LogK := by
  have hBridge1 : q11EdgeS005G035082P05LogArgument = N3.frac (17388811623462652117476939424581760500809) (16541071402965270504064395345546006250000) := by simp only [q11EdgeS005G035082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16541071402965270504064395345546006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3774160928786436425357920070140955342089 : Int) * 17388811623462652117476939424581760500809 + (-3967589029059823163770126939903649159449 : Int) * 16541071402965270504064395345546006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G035082P05LogArgument.num = (17388811623462652117476939424581760500809 : Int) ∧ q11EdgeS005G035082P05LogArgument.den = (16541071402965270504064395345546006250000 : Nat) := N3.canonical hInt2 (3774160928786436425357920070140955342089) (-3967589029059823163770126939903649159449) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 17388811623462652117476939424581760500809 := by decide +kernel
  have hInt6 : (17388811623462652117476939424581760500809 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 17388811623462652117476939424581760500809 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 16541071402965270504064395345546006250000 := by decide +kernel
  have hInt9 : (16541071402965270504064395345546006250000 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 16541071402965270504064395345546006250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17388811623462652117476939424581760500809 : Int) * 1 * (16541071402965270504064395345546006250000 : Int) = (17388811623462652117476939424581760500809 : Int) * 16541071402965270504064395345546006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P05LogArgument / pow2z (0 : Int)) = N3.frac (17388811623462652117476939424581760500809) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16541071402965270504064395345546006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (17388811623462652117476939424581760500809 : Int) * 3 ≤ (4 : Int) * 16541071402965270504064395345546006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G035082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (16541071402965270504064395345546006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 16541071402965270504064395345546006250000 ≤ (17388811623462652117476939424581760500809 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G035082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 133 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G035082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G035082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17388811623462652117476939424581760500809 : Int) - (Nat.log2 16541071402965270504064395345546006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G035082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G035082P05LogDown_exact : rdn (q11EdgeS005G035082P05LogArgument / pow2z q11EdgeS005G035082P05LogK) = q11EdgeS005G035082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G035082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G035082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P05LogArgument = N3.frac (17388811623462652117476939424581760500809) (16541071402965270504064395345546006250000) := by simp only [q11EdgeS005G035082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17388811623462652117476939424581760500809 : Int) * 1 * (16541071402965270504064395345546006250000 : Int) = (17388811623462652117476939424581760500809 : Int) * 16541071402965270504064395345546006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P05LogArgument / pow2z q11EdgeS005G035082P05LogK) = N3.frac (17388811623462652117476939424581760500809) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16541071402965270504064395345546006250000 : Nat) := by decide +kernel
  have hInt17 : (1155862284094 : Int) * 16541071402965270504064395345546006250000 ≤ (17388811623462652117476939424581760500809 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (17388811623462652117476939424581760500809 : Int) * 1099511627776 < ((1155862284094 : Int)+1) * 16541071402965270504064395345546006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G035082P05LogArgument / pow2z q11EdgeS005G035082P05LogK)) = N3.frac (1155862284094) 1099511627776 := root129_rdn_cert (1155862284094 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082P05LogDown = N3.frac (577931142047) (549755813888) := by simp only [q11EdgeS005G035082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155862284094 : Int) * 549755813888 = (577931142047 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G035082P05LogArgument / pow2z q11EdgeS005G035082P05LogK)) = q11EdgeS005G035082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082P05LogUp_exact : rup (q11EdgeS005G035082P05LogArgument / pow2z q11EdgeS005G035082P05LogK) = q11EdgeS005G035082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G035082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G035082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G035082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P05LogArgument = N3.frac (17388811623462652117476939424581760500809) (16541071402965270504064395345546006250000) := by simp only [q11EdgeS005G035082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16541071402965270504064395345546006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17388811623462652117476939424581760500809 : Int) * 1 * (16541071402965270504064395345546006250000 : Int) = (17388811623462652117476939424581760500809 : Int) * 16541071402965270504064395345546006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P05LogArgument / pow2z q11EdgeS005G035082P05LogK) = N3.frac (17388811623462652117476939424581760500809) (16541071402965270504064395345546006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16541071402965270504064395345546006250000 : Nat) := by decide +kernel
  have hInt17 : ((1155862284095 : Int)-1) * 16541071402965270504064395345546006250000 < (17388811623462652117476939424581760500809 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (17388811623462652117476939424581760500809 : Int) * 1099511627776 ≤ (1155862284095 : Int) * 16541071402965270504064395345546006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G035082P05LogArgument / pow2z q11EdgeS005G035082P05LogK)) = N3.frac (1155862284095) 1099511627776 := root129_rup_cert (1155862284095 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G035082P05LogUp = N3.frac (1155862284095) (1099511627776) := by simp only [q11EdgeS005G035082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155862284095 : Int) * 1099511627776 = (1155862284095 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G035082P05LogArgument / pow2z q11EdgeS005G035082P05LogK)) = q11EdgeS005G035082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G035082P05LogY_exact : logCoordinate q11EdgeS005G035082P05LogDown = q11EdgeS005G035082P05LogY := by
  have hBridge1 : q11EdgeS005G035082P05LogDown = N3.frac (577931142047) (549755813888) := by simp only [q11EdgeS005G035082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((577931142047 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (28175328159 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G035082P05LogDown - (1 : Rat)) = N3.frac (28175328159) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((577931142047 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1127686955935 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G035082P05LogDown + (1 : Rat)) = N3.frac (1127686955935) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28175328159 : Int) * 549755813888 * (1127686955935 : Int) = (28175328159 : Int) * 549755813888 * (1127686955935 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G035082P05LogDown - (1 : Rat)) / (q11EdgeS005G035082P05LogDown + (1 : Rat))) = N3.frac (28175328159) (1127686955935) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G035082P05LogDown = ((q11EdgeS005G035082P05LogDown - (1 : Rat)) / (q11EdgeS005G035082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G035082P05LogDown = N3.frac (28175328159) (1127686955935) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28175328159 : Int) * 1127686955935 = (28175328159 : Int) * 1127686955935 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G035082P05LogDown = q11EdgeS005G035082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G035082P05LogH0 : Rat := ((23284879980617646099894378813807308882320134696622965655382041610894938206819278394605585140886239568651504287146401686612 : Rat) / 23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375)
def q11EdgeS005G035082P05LogH1 : Rat := ((18313409365818771120478306744002010495399693983188166501747141175512661518853833121587208462029031 : Rat) / 54919648657423809600016719025067053389633735596343029139810295631474211857059488895643733570703125)
def q11EdgeS005G035082P05LogH2 : Rat := ((2880401828850421722984174153034703035414434585033403783412926205101061792 : Rat) / 14395587102604496393054141102581440127833151341016826752130390351257234375)
def q11EdgeS005G035082P05LogH3 : Rat := ((1617950190070041167156387708470657644584808653957 : Rat) / 11320152245766053406309650442213251914375162954375)
def q11EdgeS005G035082P05LogH4 : Rat := ((1272327383499747181266364 : Rat) / 11445100835273519685518025)
def q11EdgeS005G035082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P05LogP1 : Rat := ((793849116867338329281 : Rat) / 1271677870585946631724225)
def q11EdgeS005G035082P05LogP2 : Rat := ((630196420351052988697553308631956381976961 : Rat) / 1617164606538007629472807206030464559196451850625)
def q11EdgeS005G035082P05LogP3 : Rat := ((500280871748641335092859772146391406104243626286838813573695041 : Rat) / 2056512443229213770436305871797348589690450191573832393161484335893890625)
def q11EdgeS005G035082P05LogP4 : Rat := ((397147528223281073538235316591512510091716268099992406337786319395386637830734795521 : Rat) / 2615221364639229028572224715479383494744463599825858530467156934832105326526642328363987312890625)
def q11EdgeS005G035082P05LogP5 : Rat := ((315275214546098004455118498926873458004762598401757811429700157010723798924513867569927957055777301950401 : Rat) / 3325719136095288239320483339877321886937593418189661310647207379036744365593790412229978454914405190943163301912587890625)
def q11EdgeS005G035082P05LogP6 : Rat := ((250280950637580519934181353990136016889054928989852359288379146767051470460851643459861619425631775556482310497978666067991681 : Rat) / 4229243429156590191070956081168047825899801380745746965748633758514912782581206826961840946429861759692482460350810043587122142080759199462890625)
theorem q11EdgeS005G035082P05LogH6_exact : hsum (q11EdgeS005G035082P05LogY ^ 2) 6 0 = q11EdgeS005G035082P05LogH6 := by
  have hBridge1 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge8 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G035082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G035082P05LogH5_exact : hsum (q11EdgeS005G035082P05LogY ^ 2) 5 1 = q11EdgeS005G035082P05LogH5 := by
  have hBridge1 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge8 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (793849116867338329281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1271677870585946631724225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH6)) = q11EdgeS005G035082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P05LogY ^ 2) 5 0 q11EdgeS005G035082P05LogH6 q11EdgeS005G035082P05LogH5 q11EdgeS005G035082P05LogH6_exact hBridge32
theorem q11EdgeS005G035082P05LogH4_exact : hsum (q11EdgeS005G035082P05LogY ^ 2) 4 2 = q11EdgeS005G035082P05LogH4 := by
  have hBridge1 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge8 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P05LogH4 = N3.frac (1272327383499747181266364) (11445100835273519685518025) := by simp only [q11EdgeS005G035082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (793849116867338329281 : Int) * (1 : Int) * (1271677870585946631724225 : Int) = (72168101533394393571 : Int) * 1271677870585946631724225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH5) = N3.frac (72168101533394393571) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11445100835273519685518025 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1271677870585946631724225 + (72168101533394393571 : Int) * 9) * (11445100835273519685518025 : Int) = (1272327383499747181266364 : Int) * 9 * 1271677870585946631724225 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH5)) = N3.frac (1272327383499747181266364) (11445100835273519685518025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11445100835273519685518025 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11445100835273519685518025 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1272327383499747181266364 : Int) * 11445100835273519685518025 = (1272327383499747181266364 : Int) * 11445100835273519685518025 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH5)) = q11EdgeS005G035082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P05LogY ^ 2) 4 1 q11EdgeS005G035082P05LogH5 q11EdgeS005G035082P05LogH4 q11EdgeS005G035082P05LogH5_exact hBridge32
theorem q11EdgeS005G035082P05LogH3_exact : hsum (q11EdgeS005G035082P05LogY ^ 2) 3 3 = q11EdgeS005G035082P05LogH3 := by
  have hBridge1 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge8 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P05LogH3 = N3.frac (1617950190070041167156387708470657644584808653957) (11320152245766053406309650442213251914375162954375) := by simp only [q11EdgeS005G035082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P05LogH4 = N3.frac (1272327383499747181266364) (11445100835273519685518025) := by simp only [q11EdgeS005G035082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11445100835273519685518025 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1617164606538007629472807206030464559196451850625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (793849116867338329281 : Int) * (1272327383499747181266364 : Int) * (1617164606538007629472807206030464559196451850625 : Int) = (112226218861933954797214634313297912622400476 : Int) * 1271677870585946631724225 * 11445100835273519685518025 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH4) = N3.frac (112226218861933954797214634313297912622400476) (1617164606538007629472807206030464559196451850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1617164606538007629472807206030464559196451850625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11320152245766053406309650442213251914375162954375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1617164606538007629472807206030464559196451850625 + (112226218861933954797214634313297912622400476 : Int) * 7) * (11320152245766053406309650442213251914375162954375 : Int) = (1617950190070041167156387708470657644584808653957 : Int) * 7 * 1617164606538007629472807206030464559196451850625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH4)) = N3.frac (1617950190070041167156387708470657644584808653957) (11320152245766053406309650442213251914375162954375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11320152245766053406309650442213251914375162954375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11320152245766053406309650442213251914375162954375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1617950190070041167156387708470657644584808653957 : Int) * 11320152245766053406309650442213251914375162954375 = (1617950190070041167156387708470657644584808653957 : Int) * 11320152245766053406309650442213251914375162954375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH4)) = q11EdgeS005G035082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P05LogY ^ 2) 3 2 q11EdgeS005G035082P05LogH4 q11EdgeS005G035082P05LogH3 q11EdgeS005G035082P05LogH4_exact hBridge32
theorem q11EdgeS005G035082P05LogH2_exact : hsum (q11EdgeS005G035082P05LogY ^ 2) 2 4 = q11EdgeS005G035082P05LogH2 := by
  have hBridge1 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge8 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P05LogH2 = N3.frac (2880401828850421722984174153034703035414434585033403783412926205101061792) (14395587102604496393054141102581440127833151341016826752130390351257234375) := by simp only [q11EdgeS005G035082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P05LogH3 = N3.frac (1617950190070041167156387708470657644584808653957) (11320152245766053406309650442213251914375162954375) := by simp only [q11EdgeS005G035082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11320152245766053406309650442213251914375162954375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14395587102604496393054141102581440127833151341016826752130390351257234375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (793849116867338329281 : Int) * (1617950190070041167156387708470657644584808653957 : Int) * (14395587102604496393054141102581440127833151341016826752130390351257234375 : Int) = (1284408329522444373345932518415009847804316830038432986848134849614917 : Int) * 1271677870585946631724225 * 11320152245766053406309650442213251914375162954375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH3) = N3.frac (1284408329522444373345932518415009847804316830038432986848134849614917) (14395587102604496393054141102581440127833151341016826752130390351257234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14395587102604496393054141102581440127833151341016826752130390351257234375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14395587102604496393054141102581440127833151341016826752130390351257234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14395587102604496393054141102581440127833151341016826752130390351257234375 + (1284408329522444373345932518415009847804316830038432986848134849614917 : Int) * 5) * (14395587102604496393054141102581440127833151341016826752130390351257234375 : Int) = (2880401828850421722984174153034703035414434585033403783412926205101061792 : Int) * 5 * 14395587102604496393054141102581440127833151341016826752130390351257234375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH3)) = N3.frac (2880401828850421722984174153034703035414434585033403783412926205101061792) (14395587102604496393054141102581440127833151341016826752130390351257234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14395587102604496393054141102581440127833151341016826752130390351257234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14395587102604496393054141102581440127833151341016826752130390351257234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2880401828850421722984174153034703035414434585033403783412926205101061792 : Int) * 14395587102604496393054141102581440127833151341016826752130390351257234375 = (2880401828850421722984174153034703035414434585033403783412926205101061792 : Int) * 14395587102604496393054141102581440127833151341016826752130390351257234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH3)) = q11EdgeS005G035082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P05LogY ^ 2) 2 3 q11EdgeS005G035082P05LogH3 q11EdgeS005G035082P05LogH2 q11EdgeS005G035082P05LogH3_exact hBridge32
theorem q11EdgeS005G035082P05LogH1_exact : hsum (q11EdgeS005G035082P05LogY ^ 2) 1 5 = q11EdgeS005G035082P05LogH1 := by
  have hBridge1 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge8 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P05LogH1 = N3.frac (18313409365818771120478306744002010495399693983188166501747141175512661518853833121587208462029031) (54919648657423809600016719025067053389633735596343029139810295631474211857059488895643733570703125) := by simp only [q11EdgeS005G035082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P05LogH2 = N3.frac (2880401828850421722984174153034703035414434585033403783412926205101061792) (14395587102604496393054141102581440127833151341016826752130390351257234375) := by simp only [q11EdgeS005G035082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14395587102604496393054141102581440127833151341016826752130390351257234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18306549552474603200005573008355684463211245198781009713270098543824737285686496298547911190234375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (793849116867338329281 : Int) * (2880401828850421722984174153034703035414434585033403783412926205101061792 : Int) * (18306549552474603200005573008355684463211245198781009713270098543824737285686496298547911190234375 : Int) = (2286604448055973490911245215442010729482928135718929492347543895974744389112274346432423931552 : Int) * 1271677870585946631724225 * 14395587102604496393054141102581440127833151341016826752130390351257234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH2) = N3.frac (2286604448055973490911245215442010729482928135718929492347543895974744389112274346432423931552) (18306549552474603200005573008355684463211245198781009713270098543824737285686496298547911190234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18306549552474603200005573008355684463211245198781009713270098543824737285686496298547911190234375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (54919648657423809600016719025067053389633735596343029139810295631474211857059488895643733570703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18306549552474603200005573008355684463211245198781009713270098543824737285686496298547911190234375 + (2286604448055973490911245215442010729482928135718929492347543895974744389112274346432423931552 : Int) * 3) * (54919648657423809600016719025067053389633735596343029139810295631474211857059488895643733570703125 : Int) = (18313409365818771120478306744002010495399693983188166501747141175512661518853833121587208462029031 : Int) * 3 * 18306549552474603200005573008355684463211245198781009713270098543824737285686496298547911190234375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH2)) = N3.frac (18313409365818771120478306744002010495399693983188166501747141175512661518853833121587208462029031) (54919648657423809600016719025067053389633735596343029139810295631474211857059488895643733570703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54919648657423809600016719025067053389633735596343029139810295631474211857059488895643733570703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54919648657423809600016719025067053389633735596343029139810295631474211857059488895643733570703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18313409365818771120478306744002010495399693983188166501747141175512661518853833121587208462029031 : Int) * 54919648657423809600016719025067053389633735596343029139810295631474211857059488895643733570703125 = (18313409365818771120478306744002010495399693983188166501747141175512661518853833121587208462029031 : Int) * 54919648657423809600016719025067053389633735596343029139810295631474211857059488895643733570703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH2)) = q11EdgeS005G035082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P05LogY ^ 2) 1 4 q11EdgeS005G035082P05LogH2 q11EdgeS005G035082P05LogH1 q11EdgeS005G035082P05LogH2_exact hBridge32
theorem q11EdgeS005G035082P05LogH0_exact : hsum (q11EdgeS005G035082P05LogY ^ 2) 0 6 = q11EdgeS005G035082P05LogH0 := by
  have hBridge1 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge8 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G035082P05LogH0 = N3.frac (23284879980617646099894378813807308882320134696622965655382041610894938206819278394605585140886239568651504287146401686612) (23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375) := by simp only [q11EdgeS005G035082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G035082P05LogH1 = N3.frac (18313409365818771120478306744002010495399693983188166501747141175512661518853833121587208462029031) (54919648657423809600016719025067053389633735596343029139810295631474211857059488895643733570703125) := by simp only [q11EdgeS005G035082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (54919648657423809600016719025067053389633735596343029139810295631474211857059488895643733570703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (793849116867338329281 : Int) * (18313409365818771120478306744002010495399693983188166501747141175512661518853833121587208462029031 : Int) * (23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 : Int) = (4846027950628424650995434666055673756980769295336480851589957637727647662745508995735956485403232049361173758286452237 : Int) * 1271677870585946631724225 * 54919648657423809600016719025067053389633735596343029139810295631474211857059488895643733570703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH1) = N3.frac (4846027950628424650995434666055673756980769295336480851589957637727647662745508995735956485403232049361173758286452237) (23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 + (4846027950628424650995434666055673756980769295336480851589957637727647662745508995735956485403232049361173758286452237 : Int) * 1) * (23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 : Int) = (23284879980617646099894378813807308882320134696622965655382041610894938206819278394605585140886239568651504287146401686612 : Int) * 1 * 23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH1)) = N3.frac (23284879980617646099894378813807308882320134696622965655382041610894938206819278394605585140886239568651504287146401686612) (23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23284879980617646099894378813807308882320134696622965655382041610894938206819278394605585140886239568651504287146401686612 : Int) * 23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 = (23284879980617646099894378813807308882320134696622965655382041610894938206819278394605585140886239568651504287146401686612 : Int) * 23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G035082P05LogY ^ 2) * q11EdgeS005G035082P05LogH1)) = q11EdgeS005G035082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G035082P05LogY ^ 2) 0 5 q11EdgeS005G035082P05LogH1 q11EdgeS005G035082P05LogH0 q11EdgeS005G035082P05LogH1_exact hBridge32
theorem q11EdgeS005G035082P05LogP0_exact : (q11EdgeS005G035082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P05LogP0 := by
  have hBridge1 : q11EdgeS005G035082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G035082P05LogP1_exact : (q11EdgeS005G035082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P05LogP1 := by
  have hBridge1 : q11EdgeS005G035082P05LogP1 = N3.frac (793849116867338329281) (1271677870585946631724225) := by simp only [q11EdgeS005G035082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge10 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (793849116867338329281 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1 * 1271677870585946631724225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P05LogP0 * (q11EdgeS005G035082P05LogY ^ 2)) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (793849116867338329281 : Int) * 1271677870585946631724225 = (793849116867338329281 : Int) * 1271677870585946631724225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P05LogP0 * (q11EdgeS005G035082P05LogY ^ 2)) = q11EdgeS005G035082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P05LogY ^ 2) 0 q11EdgeS005G035082P05LogP0 q11EdgeS005G035082P05LogP1 q11EdgeS005G035082P05LogP0_exact hBridge19
theorem q11EdgeS005G035082P05LogP2_exact : (q11EdgeS005G035082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P05LogP2 := by
  have hBridge1 : q11EdgeS005G035082P05LogP2 = N3.frac (630196420351052988697553308631956381976961) (1617164606538007629472807206030464559196451850625) := by simp only [q11EdgeS005G035082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P05LogP1 = N3.frac (793849116867338329281) (1271677870585946631724225) := by simp only [q11EdgeS005G035082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge10 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge9.trans hBridge8
  have hInt11 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1617164606538007629472807206030464559196451850625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (793849116867338329281 : Int) * (793849116867338329281 : Int) * (1617164606538007629472807206030464559196451850625 : Int) = (630196420351052988697553308631956381976961 : Int) * 1271677870585946631724225 * 1271677870585946631724225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P05LogP1 * (q11EdgeS005G035082P05LogY ^ 2)) = N3.frac (630196420351052988697553308631956381976961) (1617164606538007629472807206030464559196451850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1617164606538007629472807206030464559196451850625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1617164606538007629472807206030464559196451850625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (630196420351052988697553308631956381976961 : Int) * 1617164606538007629472807206030464559196451850625 = (630196420351052988697553308631956381976961 : Int) * 1617164606538007629472807206030464559196451850625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P05LogP1 * (q11EdgeS005G035082P05LogY ^ 2)) = q11EdgeS005G035082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P05LogY ^ 2) 1 q11EdgeS005G035082P05LogP1 q11EdgeS005G035082P05LogP2 q11EdgeS005G035082P05LogP1_exact hBridge19
theorem q11EdgeS005G035082P05LogP3_exact : (q11EdgeS005G035082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P05LogP3 := by
  have hBridge1 : q11EdgeS005G035082P05LogP3 = N3.frac (500280871748641335092859772146391406104243626286838813573695041) (2056512443229213770436305871797348589690450191573832393161484335893890625) := by simp only [q11EdgeS005G035082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P05LogP2 = N3.frac (630196420351052988697553308631956381976961) (1617164606538007629472807206030464559196451850625) := by simp only [q11EdgeS005G035082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge10 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge9.trans hBridge8
  have hInt11 : (1617164606538007629472807206030464559196451850625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2056512443229213770436305871797348589690450191573832393161484335893890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (630196420351052988697553308631956381976961 : Int) * (793849116867338329281 : Int) * (2056512443229213770436305871797348589690450191573832393161484335893890625 : Int) = (500280871748641335092859772146391406104243626286838813573695041 : Int) * 1617164606538007629472807206030464559196451850625 * 1271677870585946631724225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P05LogP2 * (q11EdgeS005G035082P05LogY ^ 2)) = N3.frac (500280871748641335092859772146391406104243626286838813573695041) (2056512443229213770436305871797348589690450191573832393161484335893890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2056512443229213770436305871797348589690450191573832393161484335893890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2056512443229213770436305871797348589690450191573832393161484335893890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (500280871748641335092859772146391406104243626286838813573695041 : Int) * 2056512443229213770436305871797348589690450191573832393161484335893890625 = (500280871748641335092859772146391406104243626286838813573695041 : Int) * 2056512443229213770436305871797348589690450191573832393161484335893890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P05LogP2 * (q11EdgeS005G035082P05LogY ^ 2)) = q11EdgeS005G035082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P05LogY ^ 2) 2 q11EdgeS005G035082P05LogP2 q11EdgeS005G035082P05LogP3 q11EdgeS005G035082P05LogP2_exact hBridge19
theorem q11EdgeS005G035082P05LogP4_exact : (q11EdgeS005G035082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P05LogP4 := by
  have hBridge1 : q11EdgeS005G035082P05LogP4 = N3.frac (397147528223281073538235316591512510091716268099992406337786319395386637830734795521) (2615221364639229028572224715479383494744463599825858530467156934832105326526642328363987312890625) := by simp only [q11EdgeS005G035082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P05LogP3 = N3.frac (500280871748641335092859772146391406104243626286838813573695041) (2056512443229213770436305871797348589690450191573832393161484335893890625) := by simp only [q11EdgeS005G035082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge10 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge9.trans hBridge8
  have hInt11 : (2056512443229213770436305871797348589690450191573832393161484335893890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2615221364639229028572224715479383494744463599825858530467156934832105326526642328363987312890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (500280871748641335092859772146391406104243626286838813573695041 : Int) * (793849116867338329281 : Int) * (2615221364639229028572224715479383494744463599825858530467156934832105326526642328363987312890625 : Int) = (397147528223281073538235316591512510091716268099992406337786319395386637830734795521 : Int) * 2056512443229213770436305871797348589690450191573832393161484335893890625 * 1271677870585946631724225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P05LogP3 * (q11EdgeS005G035082P05LogY ^ 2)) = N3.frac (397147528223281073538235316591512510091716268099992406337786319395386637830734795521) (2615221364639229028572224715479383494744463599825858530467156934832105326526642328363987312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2615221364639229028572224715479383494744463599825858530467156934832105326526642328363987312890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2615221364639229028572224715479383494744463599825858530467156934832105326526642328363987312890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (397147528223281073538235316591512510091716268099992406337786319395386637830734795521 : Int) * 2615221364639229028572224715479383494744463599825858530467156934832105326526642328363987312890625 = (397147528223281073538235316591512510091716268099992406337786319395386637830734795521 : Int) * 2615221364639229028572224715479383494744463599825858530467156934832105326526642328363987312890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P05LogP3 * (q11EdgeS005G035082P05LogY ^ 2)) = q11EdgeS005G035082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P05LogY ^ 2) 3 q11EdgeS005G035082P05LogP3 q11EdgeS005G035082P05LogP4 q11EdgeS005G035082P05LogP3_exact hBridge19
theorem q11EdgeS005G035082P05LogP5_exact : (q11EdgeS005G035082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P05LogP5 := by
  have hBridge1 : q11EdgeS005G035082P05LogP5 = N3.frac (315275214546098004455118498926873458004762598401757811429700157010723798924513867569927957055777301950401) (3325719136095288239320483339877321886937593418189661310647207379036744365593790412229978454914405190943163301912587890625) := by simp only [q11EdgeS005G035082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P05LogP4 = N3.frac (397147528223281073538235316591512510091716268099992406337786319395386637830734795521) (2615221364639229028572224715479383494744463599825858530467156934832105326526642328363987312890625) := by simp only [q11EdgeS005G035082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge10 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge9.trans hBridge8
  have hInt11 : (2615221364639229028572224715479383494744463599825858530467156934832105326526642328363987312890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3325719136095288239320483339877321886937593418189661310647207379036744365593790412229978454914405190943163301912587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (397147528223281073538235316591512510091716268099992406337786319395386637830734795521 : Int) * (793849116867338329281 : Int) * (3325719136095288239320483339877321886937593418189661310647207379036744365593790412229978454914405190943163301912587890625 : Int) = (315275214546098004455118498926873458004762598401757811429700157010723798924513867569927957055777301950401 : Int) * 2615221364639229028572224715479383494744463599825858530467156934832105326526642328363987312890625 * 1271677870585946631724225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P05LogP4 * (q11EdgeS005G035082P05LogY ^ 2)) = N3.frac (315275214546098004455118498926873458004762598401757811429700157010723798924513867569927957055777301950401) (3325719136095288239320483339877321886937593418189661310647207379036744365593790412229978454914405190943163301912587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3325719136095288239320483339877321886937593418189661310647207379036744365593790412229978454914405190943163301912587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3325719136095288239320483339877321886937593418189661310647207379036744365593790412229978454914405190943163301912587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (315275214546098004455118498926873458004762598401757811429700157010723798924513867569927957055777301950401 : Int) * 3325719136095288239320483339877321886937593418189661310647207379036744365593790412229978454914405190943163301912587890625 = (315275214546098004455118498926873458004762598401757811429700157010723798924513867569927957055777301950401 : Int) * 3325719136095288239320483339877321886937593418189661310647207379036744365593790412229978454914405190943163301912587890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P05LogP4 * (q11EdgeS005G035082P05LogY ^ 2)) = q11EdgeS005G035082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P05LogY ^ 2) 4 q11EdgeS005G035082P05LogP4 q11EdgeS005G035082P05LogP5 q11EdgeS005G035082P05LogP4_exact hBridge19
theorem q11EdgeS005G035082P05LogP6_exact : (q11EdgeS005G035082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P05LogP6 := by
  have hBridge1 : q11EdgeS005G035082P05LogP6 = N3.frac (250280950637580519934181353990136016889054928989852359288379146767051470460851643459861619425631775556482310497978666067991681) (4229243429156590191070956081168047825899801380745746965748633758514912782581206826961840946429861759692482460350810043587122142080759199462890625) := by simp only [q11EdgeS005G035082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082P05LogP5 = N3.frac (315275214546098004455118498926873458004762598401757811429700157010723798924513867569927957055777301950401) (3325719136095288239320483339877321886937593418189661310647207379036744365593790412229978454914405190943163301912587890625) := by simp only [q11EdgeS005G035082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge8 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge10 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge9.trans hBridge8
  have hInt11 : (3325719136095288239320483339877321886937593418189661310647207379036744365593790412229978454914405190943163301912587890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4229243429156590191070956081168047825899801380745746965748633758514912782581206826961840946429861759692482460350810043587122142080759199462890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (315275214546098004455118498926873458004762598401757811429700157010723798924513867569927957055777301950401 : Int) * (793849116867338329281 : Int) * (4229243429156590191070956081168047825899801380745746965748633758514912782581206826961840946429861759692482460350810043587122142080759199462890625 : Int) = (250280950637580519934181353990136016889054928989852359288379146767051470460851643459861619425631775556482310497978666067991681 : Int) * 3325719136095288239320483339877321886937593418189661310647207379036744365593790412229978454914405190943163301912587890625 * 1271677870585946631724225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G035082P05LogP5 * (q11EdgeS005G035082P05LogY ^ 2)) = N3.frac (250280950637580519934181353990136016889054928989852359288379146767051470460851643459861619425631775556482310497978666067991681) (4229243429156590191070956081168047825899801380745746965748633758514912782581206826961840946429861759692482460350810043587122142080759199462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4229243429156590191070956081168047825899801380745746965748633758514912782581206826961840946429861759692482460350810043587122142080759199462890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4229243429156590191070956081168047825899801380745746965748633758514912782581206826961840946429861759692482460350810043587122142080759199462890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (250280950637580519934181353990136016889054928989852359288379146767051470460851643459861619425631775556482310497978666067991681 : Int) * 4229243429156590191070956081168047825899801380745746965748633758514912782581206826961840946429861759692482460350810043587122142080759199462890625 = (250280950637580519934181353990136016889054928989852359288379146767051470460851643459861619425631775556482310497978666067991681 : Int) * 4229243429156590191070956081168047825899801380745746965748633758514912782581206826961840946429861759692482460350810043587122142080759199462890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G035082P05LogP5 * (q11EdgeS005G035082P05LogY ^ 2)) = q11EdgeS005G035082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P05LogY ^ 2) 5 q11EdgeS005G035082P05LogP5 q11EdgeS005G035082P05LogP6 q11EdgeS005G035082P05LogP5_exact hBridge19
def q11EdgeS005G035082P05LogPositive : QI := ⟨((54954168705 : Rat) / 1099511627776), ((54954168707 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G035082P05LogPositive_exact : logPos q11EdgeS005G035082P05LogArgument q11EdgeS005G035082P05LogK = q11EdgeS005G035082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G035082P05LogArgument q11EdgeS005G035082P05LogK q11EdgeS005G035082P05LogDown q11EdgeS005G035082P05LogUp q11EdgeS005G035082P05LogY q11EdgeS005G035082P05LogH0 q11EdgeS005G035082P05LogP6 q11EdgeS005G035082P05LogPositive
    q11EdgeS005G035082P05LogDown_exact q11EdgeS005G035082P05LogUp_exact q11EdgeS005G035082P05LogY_exact q11EdgeS005G035082P05LogH0_exact q11EdgeS005G035082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P05LogDown = N3.frac (577931142047) (549755813888) := by simp only [q11EdgeS005G035082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P05LogUp = N3.frac (1155862284095) (1099511627776) := by simp only [q11EdgeS005G035082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P05LogY = N3.frac (28175328159) (1127686955935) := by simp only [q11EdgeS005G035082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G035082P05LogH0 = N3.frac (23284879980617646099894378813807308882320134696622965655382041610894938206819278394605585140886239568651504287146401686612) (23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375) := by simp only [q11EdgeS005G035082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P05LogP6 = N3.frac (250280950637580519934181353990136016889054928989852359288379146767051470460851643459861619425631775556482310497978666067991681) (4229243429156590191070956081168047825899801380745746965748633758514912782581206826961840946429861759692482460350810043587122142080759199462890625) := by simp only [q11EdgeS005G035082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (577931142047 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G035082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1127686955935 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1127686955935 ≤ (28175328159 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G035082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28175328159 : Int) * (23284879980617646099894378813807308882320134696622965655382041610894938206819278394605585140886239568651504287146401686612 : Int) * (26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625 : Int) = (656059134596831738370650618318478087952045308370433966436175526902357873649160180375591056718684047934246742399345233196324176907308 : Int) * 1127686955935 * 23280033952667017675243383379141253208563153927327629174530451653257210559156532885609849184400836336602143113388115234375 := by decide +kernel
  have hBridge21 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogH0) = N3.frac (656059134596831738370650618318478087952045308370433966436175526902357873649160180375591056718684047934246742399345233196324176907308) (26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (656059134596831738370650618318478087952045308370433966436175526902357873649160180375591056718684047934246742399345233196324176907308 : Int) * (26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625 : Int) = (1312118269193663476741301236636956175904090616740867932872351053804715747298320360751182113437368095868493484798690466392648353814616 : Int) * 1 * 26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogH0)) = N3.frac (1312118269193663476741301236636956175904090616740867932872351053804715747298320360751182113437368095868493484798690466392648353814616) (26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4229243429156590191070956081168047825899801380745746965748633758514912782581206826961840946429861759692482460350810043587122142080759199462890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4769262648533696017013086480762472631975441871374281316002839511524859882091021618635238701283130213770478027416384310264186436370087908576054615902099609375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28175328159 : Int) * (250280950637580519934181353990136016889054928989852359288379146767051470460851643459861619425631775556482310497978666067991681 : Int) * (4769262648533696017013086480762472631975441871374281316002839511524859882091021618635238701283130213770478027416384310264186436370087908576054615902099609375 : Int) = (7051747916160311426931400729691026324894288919665532603910454175374099109077990017096067272046344372201723937959079622646743818257045279 : Int) * 1127686955935 * 4229243429156590191070956081168047825899801380745746965748633758514912782581206826961840946429861759692482460350810043587122142080759199462890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogP6) = N3.frac (7051747916160311426931400729691026324894288919665532603910454175374099109077990017096067272046344372201723937959079622646743818257045279) (4769262648533696017013086480762472631975441871374281316002839511524859882091021618635238701283130213770478027416384310264186436370087908576054615902099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1127686955935 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (28175328159 : Int) * (28175328159 : Int) * (1271677870585946631724225 : Int) = (793849116867338329281 : Int) * 1127686955935 * 1127686955935 := by decide +kernel
  have hBridge36 : (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) = N3.frac (793849116867338329281) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G035082P05LogY ^ 2) = (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogY) := pow_two q11EdgeS005G035082P05LogY
  have hBridge38 : (q11EdgeS005G035082P05LogY ^ 2) = N3.frac (793849116867338329281) (1271677870585946631724225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1271677870585946631724225 - (793849116867338329281 : Int) * 1) * (1271677870585946631724225 : Int) = (1270884021469079293394944 : Int) * 1 * 1271677870585946631724225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G035082P05LogY ^ 2)) = N3.frac (1270884021469079293394944) (1271677870585946631724225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4769262648533696017013086480762472631975441871374281316002839511524859882091021618635238701283130213770478027416384310264186436370087908576054615902099609375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1271677870585946631724225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4766285420550714477145370680129441383481735846799951026119681142204386062469560403849528954995940848591532105042936240512144584408010760300947046400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1270884021469079293394944 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (7051747916160311426931400729691026324894288919665532603910454175374099109077990017096067272046344372201723937959079622646743818257045279 : Int) * 1271677870585946631724225 * (4766285420550714477145370680129441383481735846799951026119681142204386062469560403849528954995940848591532105042936240512144584408010760300947046400000000000 : Int) = (7051747916160311426931400729691026324894288919665532603910454175374099109077990017096067272046344372201723937959079622646743818257045279 : Int) * 4769262648533696017013086480762472631975441871374281316002839511524859882091021618635238701283130213770478027416384310264186436370087908576054615902099609375 * (1270884021469079293394944 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogP6) / ((1 : Rat) - (q11EdgeS005G035082P05LogY ^ 2))) = N3.frac (7051747916160311426931400729691026324894288919665532603910454175374099109077990017096067272046344372201723937959079622646743818257045279) (4766285420550714477145370680129441383481735846799951026119681142204386062469560403849528954995940848591532105042936240512144584408010760300947046400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4766285420550714477145370680129441383481735846799951026119681142204386062469560403849528954995940848591532105042936240512144584408010760300947046400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (7051747916160311426931400729691026324894288919665532603910454175374099109077990017096067272046344372201723937959079622646743818257045279 : Int) * (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 : Int) = (7051747916160311426931400729691026324894288919665532603910454175374099109077990017096067272046344372201723937959079622646743818257045279 : Int) * 1 * 4766285420550714477145370680129441383481735846799951026119681142204386062469560403849528954995940848591532105042936240512144584408010760300947046400000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogP6) / ((1 : Rat) - (q11EdgeS005G035082P05LogY ^ 2)))) = N3.frac (7051747916160311426931400729691026324894288919665532603910454175374099109077990017096067272046344372201723937959079622646743818257045279) (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G035082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G035082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G035082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G035082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1155862284095 : Int) * 549755813888 - (577931142047 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G035082P05LogUp - q11EdgeS005G035082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1155862284094 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (577931142047 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1155862284094 : Int) = (1 : Int) * 1099511627776 * (577931142047 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G035082P05LogUp - q11EdgeS005G035082P05LogDown) / q11EdgeS005G035082P05LogDown) = N3.frac (1) (1155862284094) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1312118269193663476741301236636956175904090616740867932872351053804715747298320360751182113437368095868493484798690466392648353814616 : Int) * 2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 - (7051747916160311426931400729691026324894288919665532603910454175374099109077990017096067272046344372201723937959079622646743818257045279 : Int) * 26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625) * (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 : Int) = (119110724471135069821932928787239769871181425671696447661089785771703305548615838968921996307937566309791488583197881737985173697511465264130973167132076257 : Int) * 26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625 * 2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogP6) / ((1 : Rat) - (q11EdgeS005G035082P05LogY ^ 2))))) = N3.frac (119110724471135069821932928787239769871181425671696447661089785771703305548615838968921996307937566309791488583197881737985173697511465264130973167132076257) (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G035082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((119110724471135069821932928787239769871181425671696447661089785771703305548615838968921996307937566309791488583197881737985173697511465264130973167132076257 : Int) * 1 + (0 : Int) * 2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000) * (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 : Int) = (119110724471135069821932928787239769871181425671696447661089785771703305548615838968921996307937566309791488583197881737985173697511465264130973167132076257 : Int) * 2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogP6) / ((1 : Rat) - (q11EdgeS005G035082P05LogY ^ 2))))) + ((q11EdgeS005G035082P05LogK : Rat) * L2.lo)) = N3.frac (119110724471135069821932928787239769871181425671696447661089785771703305548615838968921996307937566309791488583197881737985173697511465264130973167132076257) (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (476628542055071447714537068012944138348173584679995102611968114220438606246956040384952895499594084859153210504293624051214458440801076030094704640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1312118269193663476741301236636956175904090616740867932872351053804715747298320360751182113437368095868493484798690466392648353814616 : Int) * 2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 + (7051747916160311426931400729691026324894288919665532603910454175374099109077990017096067272046344372201723937959079622646743818257045279 : Int) * 26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625) * (476628542055071447714537068012944138348173584679995102611968114220438606246956040384952895499594084859153210504293624051214458440801076030094704640000000000 : Int) = (23822144894227013967207284923912078545008845426215700062175672722206874151287349463934038905218709268796724625458114096477724314685924901884892160729233363 : Int) * 26252590622146515036870051413073973805145634727510934353246741857822311903044569810942092392811421615291007788733867212859342822265625 * 2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogP6) / ((1 : Rat) - (q11EdgeS005G035082P05LogY ^ 2))))) = N3.frac (23822144894227013967207284923912078545008845426215700062175672722206874151287349463934038905218709268796724625458114096477724314685924901884892160729233363) (476628542055071447714537068012944138348173584679995102611968114220438606246956040384952895499594084859153210504293624051214458440801076030094704640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (476628542055071447714537068012944138348173584679995102611968114220438606246956040384952895499594084859153210504293624051214458440801076030094704640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1155862284094 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (9727113103164723422745654449243757925472930299591736787999349269804869515244000824182712153052940507329657357230482123494172621240838286328463360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((23822144894227013967207284923912078545008845426215700062175672722206874151287349463934038905218709268796724625458114096477724314685924901884892160729233363 : Int) * 1155862284094 + (1 : Int) * 476628542055071447714537068012944138348173584679995102611968114220438606246956040384952895499594084859153210504293624051214458440801076030094704640000000000) * (9727113103164723422745654449243757925472930299591736787999349269804869515244000824182712153052940507329657357230482123494172621240838286328463360000000000 : Int) = (486166222339579010598484901451078760651892989429007424442065117257742913562908789211215987932482873877162156490758377253401449178217246483318177974065987 : Int) * 476628542055071447714537068012944138348173584679995102611968114220438606246956040384952895499594084859153210504293624051214458440801076030094704640000000000 * 1155862284094 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogP6) / ((1 : Rat) - (q11EdgeS005G035082P05LogY ^ 2))))) + ((q11EdgeS005G035082P05LogUp - q11EdgeS005G035082P05LogDown) / q11EdgeS005G035082P05LogDown)) = N3.frac (486166222339579010598484901451078760651892989429007424442065117257742913562908789211215987932482873877162156490758377253401449178217246483318177974065987) (9727113103164723422745654449243757925472930299591736787999349269804869515244000824182712153052940507329657357230482123494172621240838286328463360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G035082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9727113103164723422745654449243757925472930299591736787999349269804869515244000824182712153052940507329657357230482123494172621240838286328463360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (9727113103164723422745654449243757925472930299591736787999349269804869515244000824182712153052940507329657357230482123494172621240838286328463360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((486166222339579010598484901451078760651892989429007424442065117257742913562908789211215987932482873877162156490758377253401449178217246483318177974065987 : Int) * 1 + (0 : Int) * 9727113103164723422745654449243757925472930299591736787999349269804869515244000824182712153052940507329657357230482123494172621240838286328463360000000000) * (9727113103164723422745654449243757925472930299591736787999349269804869515244000824182712153052940507329657357230482123494172621240838286328463360000000000 : Int) = (486166222339579010598484901451078760651892989429007424442065117257742913562908789211215987932482873877162156490758377253401449178217246483318177974065987 : Int) * 9727113103164723422745654449243757925472930299591736787999349269804869515244000824182712153052940507329657357230482123494172621240838286328463360000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogP6) / ((1 : Rat) - (q11EdgeS005G035082P05LogY ^ 2))))) + ((q11EdgeS005G035082P05LogUp - q11EdgeS005G035082P05LogDown) / q11EdgeS005G035082P05LogDown)) + ((q11EdgeS005G035082P05LogK : Rat) * L2.hi)) = N3.frac (486166222339579010598484901451078760651892989429007424442065117257742913562908789211215987932482873877162156490758377253401449178217246483318177974065987) (9727113103164723422745654449243757925472930299591736787999349269804869515244000824182712153052940507329657357230482123494172621240838286328463360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 : Nat) := by decide +kernel
  have hInt113 : (54954168705 : Int) * 2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 ≤ (119110724471135069821932928787239769871181425671696447661089785771703305548615838968921996307937566309791488583197881737985173697511465264130973167132076257 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (119110724471135069821932928787239769871181425671696447661089785771703305548615838968921996307937566309791488583197881737985173697511465264130973167132076257 : Int) * 1099511627776 < ((54954168705 : Int)+1) * 2383142710275357238572685340064720691740867923399975513059840571102193031234780201924764477497970424295766052521468120256072292204005380150473523200000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogP6) / ((1 : Rat) - (q11EdgeS005G035082P05LogY ^ 2))))) + ((q11EdgeS005G035082P05LogK : Rat) * L2.lo))) = N3.frac (54954168705) 1099511627776 := root129_rdn_cert (54954168705 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9727113103164723422745654449243757925472930299591736787999349269804869515244000824182712153052940507329657357230482123494172621240838286328463360000000000 : Nat) := by decide +kernel
  have hInt117 : ((54954168707 : Int)-1) * 9727113103164723422745654449243757925472930299591736787999349269804869515244000824182712153052940507329657357230482123494172621240838286328463360000000000 < (486166222339579010598484901451078760651892989429007424442065117257742913562908789211215987932482873877162156490758377253401449178217246483318177974065987 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (486166222339579010598484901451078760651892989429007424442065117257742913562908789211215987932482873877162156490758377253401449178217246483318177974065987 : Int) * 1099511627776 ≤ (54954168707 : Int) * 9727113103164723422745654449243757925472930299591736787999349269804869515244000824182712153052940507329657357230482123494172621240838286328463360000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogP6) / ((1 : Rat) - (q11EdgeS005G035082P05LogY ^ 2))))) + ((q11EdgeS005G035082P05LogUp - q11EdgeS005G035082P05LogDown) / q11EdgeS005G035082P05LogDown)) + ((q11EdgeS005G035082P05LogK : Rat) * L2.hi))) = N3.frac (54954168707) 1099511627776 := root129_rup_cert (54954168707 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G035082P05LogPositive.lo = N3.frac (54954168705) (1099511627776) := by simp only [q11EdgeS005G035082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G035082P05LogPositive.hi = N3.frac (54954168707) (1099511627776) := by simp only [q11EdgeS005G035082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (54954168705 : Int) * 1099511627776 = (54954168705 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogP6) / ((1 : Rat) - (q11EdgeS005G035082P05LogY ^ 2))))) + ((q11EdgeS005G035082P05LogK : Rat) * L2.lo))) = q11EdgeS005G035082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (54954168707 : Int) * 1099511627776 = (54954168707 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G035082P05LogY * q11EdgeS005G035082P05LogP6) / ((1 : Rat) - (q11EdgeS005G035082P05LogY ^ 2))))) + ((q11EdgeS005G035082P05LogUp - q11EdgeS005G035082P05LogDown) / q11EdgeS005G035082P05LogDown)) + ((q11EdgeS005G035082P05LogK : Rat) * L2.hi))) = q11EdgeS005G035082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G035082P05LogValue : QI := ⟨((54954168705 : Rat) / 1099511627776), ((54954168707 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G035082P05LogValue_exact : logI q11EdgeS005G035082P05LogArgument = q11EdgeS005G035082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G035082P05LogArgument q11EdgeS005G035082P05LogK q11EdgeS005G035082P05LogPositive q11EdgeS005G035082P05LogValue q11EdgeS005G035082P05LogK_exact q11EdgeS005G035082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P05LogArgument = N3.frac (17388811623462652117476939424581760500809) (16541071402965270504064395345546006250000) := by simp only [q11EdgeS005G035082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (16541071402965270504064395345546006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 16541071402965270504064395345546006250000 < (17388811623462652117476939424581760500809 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G035082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P05LogPositive.lo = N3.frac (54954168705) (1099511627776) := by simp only [q11EdgeS005G035082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G035082P05LogPositive.hi = N3.frac (54954168707) (1099511627776) := by simp only [q11EdgeS005G035082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G035082P05LogValue.lo = N3.frac (54954168705) (1099511627776) := by simp only [q11EdgeS005G035082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G035082P05LogValue.hi = N3.frac (54954168707) (1099511627776) := by simp only [q11EdgeS005G035082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (54954168705 : Int) * 1099511627776 = (54954168705 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G035082P05LogPositive.lo = q11EdgeS005G035082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (54954168707 : Int) * 1099511627776 = (54954168707 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G035082P05LogPositive.hi = q11EdgeS005G035082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G035082P05AtanMagnitude : Rat := ((127858433978630376803 : Rat) / 32265035006875000000)
def q11EdgeS005G035082P05AtanReduced : Rat := ((32265035006875000000 : Rat) / 127858433978630376803)
def q11EdgeS005G035082P05AtanRatio : Rat := ((1201706048869623197 : Rat) / 543698770921396507212)
def q11EdgeS005G035082P05AtanDown : Rat := ((2430187163 : Rat) / 1099511627776)
def q11EdgeS005G035082P05AtanUp : Rat := ((607546791 : Rat) / 274877906944)
def q11EdgeS005G035082P05AtanIndex : Nat := 1
theorem q11EdgeS005G035082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G035082P05AtanArgument = q11EdgeS005G035082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G035082P05AtanArgument = N3.frac (-127858433978630376803) (32265035006875000000) := by simp only [q11EdgeS005G035082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (32265035006875000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-127858433978630376803 : Int) * 1 < (0 : Int) * 32265035006875000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G035082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G035082P05AtanArgument) = N3.frac (127858433978630376803) (32265035006875000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-127858433978630376803) (32265035006875000000))
  have hBridge8 : q11EdgeS005G035082P05AtanMagnitude = N3.frac (127858433978630376803) (32265035006875000000) := by simp only [q11EdgeS005G035082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32265035006875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32265035006875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (127858433978630376803 : Int) * 32265035006875000000 = (127858433978630376803 : Int) * 32265035006875000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G035082P05AtanArgument) = q11EdgeS005G035082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G035082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082P05AtanMagnitude = q11EdgeS005G035082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G035082P05AtanMagnitude = N3.frac (127858433978630376803) (32265035006875000000) := by simp only [q11EdgeS005G035082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (32265035006875000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 32265035006875000000 < (127858433978630376803 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G035082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (32265035006875000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (127858433978630376803 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (127858433978630376803 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 32265035006875000000 * (127858433978630376803 : Int) = (32265035006875000000 : Int) * 1 * (127858433978630376803 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G035082P05AtanMagnitude) = N3.frac (32265035006875000000) (127858433978630376803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G035082P05AtanReduced = N3.frac (32265035006875000000) (127858433978630376803) := by simp only [q11EdgeS005G035082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (127858433978630376803 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (127858433978630376803 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (32265035006875000000 : Int) * 127858433978630376803 = (32265035006875000000 : Int) * 127858433978630376803 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G035082P05AtanMagnitude) = q11EdgeS005G035082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G035082P05AtanIndex_exact : atIdx q11EdgeS005G035082P05AtanReduced = q11EdgeS005G035082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G035082P05AtanReduced = N3.frac (32265035006875000000) (127858433978630376803) := by simp only [q11EdgeS005G035082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (127858433978630376803 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 127858433978630376803 ≤ (32265035006875000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G035082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (127858433978630376803 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (32265035006875000000 : Int) * 8 < (3 : Int) * 127858433978630376803 := by decide +kernel
  have hBridge25 : q11EdgeS005G035082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G035082P05AtanIndex]
theorem q11EdgeS005G035082P05AtanRatio_exact : (q11EdgeS005G035082P05AtanReduced - (q11EdgeS005G035082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082P05AtanReduced * ((q11EdgeS005G035082P05AtanIndex : Rat) / 4)) = q11EdgeS005G035082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G035082P05AtanReduced = N3.frac (32265035006875000000) (127858433978630376803) := by simp only [q11EdgeS005G035082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G035082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G035082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G035082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G035082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (127858433978630376803 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (511433735914521507212 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((32265035006875000000 : Int) * 4 - (1 : Int) * 127858433978630376803) * (511433735914521507212 : Int) = (1201706048869623197 : Int) * 127858433978630376803 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G035082P05AtanReduced - ((q11EdgeS005G035082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1201706048869623197) (511433735914521507212) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (127858433978630376803 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (127858433978630376803 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32265035006875000000 : Int) * (1 : Int) * (127858433978630376803 : Int) = (8066258751718750000 : Int) * 127858433978630376803 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G035082P05AtanReduced * ((q11EdgeS005G035082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (8066258751718750000) (127858433978630376803) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127858433978630376803 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (127858433978630376803 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 127858433978630376803 + (8066258751718750000 : Int) * 1) * (127858433978630376803 : Int) = (135924692730349126803 : Int) * 1 * 127858433978630376803 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G035082P05AtanReduced * ((q11EdgeS005G035082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (135924692730349126803) (127858433978630376803) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (511433735914521507212 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (127858433978630376803 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (543698770921396507212 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (135924692730349126803 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1201706048869623197 : Int) * 127858433978630376803 * (543698770921396507212 : Int) = (1201706048869623197 : Int) * 511433735914521507212 * (135924692730349126803 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G035082P05AtanReduced - ((q11EdgeS005G035082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P05AtanReduced * ((q11EdgeS005G035082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1201706048869623197) (543698770921396507212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G035082P05AtanRatio = N3.frac (1201706048869623197) (543698770921396507212) := by simp only [q11EdgeS005G035082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (543698770921396507212 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (543698770921396507212 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1201706048869623197 : Int) * 543698770921396507212 = (1201706048869623197 : Int) * 543698770921396507212 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082P05AtanReduced - ((q11EdgeS005G035082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082P05AtanReduced * ((q11EdgeS005G035082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082P05AtanDown_exact : rdn q11EdgeS005G035082P05AtanRatio = q11EdgeS005G035082P05AtanDown := by
  have hBridge1 : q11EdgeS005G035082P05AtanRatio = N3.frac (1201706048869623197) (543698770921396507212) := by simp only [q11EdgeS005G035082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (543698770921396507212 : Nat) := by decide +kernel
  have hInt3 : (2430187163 : Int) * 543698770921396507212 ≤ (1201706048869623197 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1201706048869623197 : Int) * 1099511627776 < ((2430187163 : Int)+1) * 543698770921396507212 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G035082P05AtanRatio) = N3.frac (2430187163) 1099511627776 := root129_rdn_cert (2430187163 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2430187163 : Int) * 1099511627776 = (2430187163 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G035082P05AtanRatio) = q11EdgeS005G035082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G035082P05AtanUp_exact : rup q11EdgeS005G035082P05AtanRatio = q11EdgeS005G035082P05AtanUp := by
  have hBridge1 : q11EdgeS005G035082P05AtanRatio = N3.frac (1201706048869623197) (543698770921396507212) := by simp only [q11EdgeS005G035082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (543698770921396507212 : Nat) := by decide +kernel
  have hInt3 : ((2430187164 : Int)-1) * 543698770921396507212 < (1201706048869623197 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1201706048869623197 : Int) * 1099511627776 ≤ (2430187164 : Int) * 543698770921396507212 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G035082P05AtanRatio) = N3.frac (2430187164) 1099511627776 := root129_rup_cert (2430187164 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G035082P05AtanUp = N3.frac (607546791) (274877906944) := by simp only [q11EdgeS005G035082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2430187164 : Int) * 274877906944 = (607546791 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G035082P05AtanRatio) = q11EdgeS005G035082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G035082P05AtanH0 : Rat := ((8947481257597410598260020172102568467571885016844567562944419320634992259002632284966905958673730947969261315749075806616413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G035082P05AtanH1 : Rat := ((2467057795292812593369563307093518833581842520714520679173116481045095033238115756813481086890225883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G035082P05AtanH2 : Rat := ((1224420743389171805964460661904764151629357988142242576118925338221276372013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G035082P05AtanH3 : Rat := ((144688112342152585338682548279742665571886478758479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G035082P05AtanH4 : Rat := ((13298130863474096031870815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G035082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082P05AtanP1 : Rat := ((5905809647209988569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G035082P05AtanP2 : Rat := ((34878587589078569642163945485110667761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G035082P05AtanP3 : Rat := ((205986299064638793130224936069273525501338090296766824009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G035082P05AtanP4 : Rat := ((1216515872209025629213109293389176812160806237572813595308514265523324753121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G035082P05AtanP5 : Rat := ((7184511174076137188647986044525939159207390792028925895819966650747350854629224159317157073849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G035082P05AtanP6 : Rat := ((42430355402346812541621492814174536662404049660686424425223606776672262315581125634725248986146953452388778832081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G035082P05AtanH6_exact : hsum (-q11EdgeS005G035082P05AtanDown ^ 2) 6 0 = q11EdgeS005G035082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge8 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (-5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G035082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G035082P05AtanH5_exact : hsum (-q11EdgeS005G035082P05AtanDown ^ 2) 5 1 = q11EdgeS005G035082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge8 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (-5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5905809647209988569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH6)) = q11EdgeS005G035082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P05AtanDown ^ 2) 5 0 q11EdgeS005G035082P05AtanH6 q11EdgeS005G035082P05AtanH5 q11EdgeS005G035082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f9fa36152b64c93 : q11EdgeS005G035082P05AtanH4 = N3.frac (13298130863474096031870815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanH4_exact : hsum (-q11EdgeS005G035082P05AtanDown ^ 2) 4 2 = q11EdgeS005G035082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge8 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (-5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P05AtanH4 = N3.frac (13298130863474096031870815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f9fa36152b64c93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5905809647209988569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5905809647209988569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH5) = N3.frac (-5905809647209988569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5905809647209988569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298130863474096031870815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH5)) = N3.frac (13298130863474096031870815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298130863474096031870815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298130863474096031870815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH5)) = q11EdgeS005G035082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P05AtanDown ^ 2) 4 1 q11EdgeS005G035082P05AtanH5 q11EdgeS005G035082P05AtanH4 q11EdgeS005G035082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bbdca5d08651af3c : q11EdgeS005G035082P05AtanH3 = N3.frac (144688112342152585338682548279742665571886478758479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanH3_exact : hsum (-q11EdgeS005G035082P05AtanDown ^ 2) 3 3 = q11EdgeS005G035082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge8 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (-5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P05AtanH3 = N3.frac (144688112342152585338682548279742665571886478758479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bbdca5d08651af3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P05AtanH4 = N3.frac (13298130863474096031870815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f9fa36152b64c93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5905809647209988569 : Int) * (13298130863474096031870815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-78536229543366211750022738479053435834713735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH4) = N3.frac (-78536229543366211750022738479053435834713735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-78536229543366211750022738479053435834713735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688112342152585338682548279742665571886478758479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH4)) = N3.frac (144688112342152585338682548279742665571886478758479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688112342152585338682548279742665571886478758479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688112342152585338682548279742665571886478758479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH4)) = q11EdgeS005G035082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P05AtanDown ^ 2) 3 2 q11EdgeS005G035082P05AtanH4 q11EdgeS005G035082P05AtanH3 q11EdgeS005G035082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8fb671d5e5a91949 : q11EdgeS005G035082P05AtanH2 = N3.frac (1224420743389171805964460661904764151629357988142242576118925338221276372013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanH2_exact : hsum (-q11EdgeS005G035082P05AtanDown ^ 2) 2 4 = q11EdgeS005G035082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge8 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (-5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P05AtanH2 = N3.frac (1224420743389171805964460661904764151629357988142242576118925338221276372013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fb671d5e5a91949
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P05AtanH3 = N3.frac (144688112342152585338682548279742665571886478758479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bbdca5d08651af3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5905809647209988569 : Int) * (144688112342152585338682548279742665571886478758479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-854500449706887352901222015675967817670478512272371869551854901826551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH3) = N3.frac (-854500449706887352901222015675967817670478512272371869551854901826551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-854500449706887352901222015675967817670478512272371869551854901826551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224420743389171805964460661904764151629357988142242576118925338221276372013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH3)) = N3.frac (1224420743389171805964460661904764151629357988142242576118925338221276372013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224420743389171805964460661904764151629357988142242576118925338221276372013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224420743389171805964460661904764151629357988142242576118925338221276372013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH3)) = q11EdgeS005G035082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P05AtanDown ^ 2) 2 3 q11EdgeS005G035082P05AtanH3 q11EdgeS005G035082P05AtanH2 q11EdgeS005G035082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4597a5e8285887fa : q11EdgeS005G035082P05AtanH1 = N3.frac (2467057795292812593369563307093518833581842520714520679173116481045095033238115756813481086890225883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanH1_exact : hsum (-q11EdgeS005G035082P05AtanDown ^ 2) 1 5 = q11EdgeS005G035082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge8 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (-5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P05AtanH1 = N3.frac (2467057795292812593369563307093518833581842520714520679173116481045095033238115756813481086890225883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4597a5e8285887fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P05AtanH2 = N3.frac (1224420743389171805964460661904764151629357988142242576118925338221276372013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fb671d5e5a91949
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5905809647209988569 : Int) * (1224420743389171805964460661904764151629357988142242576118925338221276372013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7231195838551796686763532313858784281202607413270115716575989568750038524078463040123521519397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH2) = N3.frac (-7231195838551796686763532313858784281202607413270115716575989568750038524078463040123521519397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7231195838551796686763532313858784281202607413270115716575989568750038524078463040123521519397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467057795292812593369563307093518833581842520714520679173116481045095033238115756813481086890225883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH2)) = N3.frac (2467057795292812593369563307093518833581842520714520679173116481045095033238115756813481086890225883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467057795292812593369563307093518833581842520714520679173116481045095033238115756813481086890225883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467057795292812593369563307093518833581842520714520679173116481045095033238115756813481086890225883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH2)) = q11EdgeS005G035082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P05AtanDown ^ 2) 1 4 q11EdgeS005G035082P05AtanH2 q11EdgeS005G035082P05AtanH1 q11EdgeS005G035082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_73e4358e7c19d473 : q11EdgeS005G035082P05AtanH0 = N3.frac (8947481257597410598260020172102568467571885016844567562944419320634992259002632284966905958673730947969261315749075806616413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanH0_exact : hsum (-q11EdgeS005G035082P05AtanDown ^ 2) 0 6 = q11EdgeS005G035082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge8 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (-5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082P05AtanH0 = N3.frac (8947481257597410598260020172102568467571885016844567562944419320634992259002632284966905958673730947969261315749075806616413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73e4358e7c19d473
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G035082P05AtanH1 = N3.frac (2467057795292812593369563307093518833581842520714520679173116481045095033238115756813481086890225883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4597a5e8285887fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5905809647209988569 : Int) * (2467057795292812593369563307093518833581842520714520679173116481045095033238115756813481086890225883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14569973727664897739758887867676980545555308691909013815349778351751285722454424815190441946637956143175136494257931427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH1) = N3.frac (-14569973727664897739758887867676980545555308691909013815349778351751285722454424815190441946637956143175136494257931427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14569973727664897739758887867676980545555308691909013815349778351751285722454424815190441946637956143175136494257931427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947481257597410598260020172102568467571885016844567562944419320634992259002632284966905958673730947969261315749075806616413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH1)) = N3.frac (8947481257597410598260020172102568467571885016844567562944419320634992259002632284966905958673730947969261315749075806616413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947481257597410598260020172102568467571885016844567562944419320634992259002632284966905958673730947969261315749075806616413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947481257597410598260020172102568467571885016844567562944419320634992259002632284966905958673730947969261315749075806616413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G035082P05AtanDown ^ 2)) * q11EdgeS005G035082P05AtanH1)) = q11EdgeS005G035082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G035082P05AtanDown ^ 2) 0 5 q11EdgeS005G035082P05AtanH1 q11EdgeS005G035082P05AtanH0 q11EdgeS005G035082P05AtanH1_exact hBridge33
theorem q11EdgeS005G035082P05AtanP0_exact : (q11EdgeS005G035082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G035082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6a24a9ac1cc58bc : q11EdgeS005G035082P05AtanP1 = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanP1_exact : (q11EdgeS005G035082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G035082P05AtanP1 = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6a24a9ac1cc58bc
  have hBridge2 : q11EdgeS005G035082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge10 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5905809647209988569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P05AtanP0 * (q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5905809647209988569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5905809647209988569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P05AtanP0 * (q11EdgeS005G035082P05AtanDown ^ 2)) = q11EdgeS005G035082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P05AtanDown ^ 2) 0 q11EdgeS005G035082P05AtanP0 q11EdgeS005G035082P05AtanP1 q11EdgeS005G035082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4add124392449f97 : q11EdgeS005G035082P05AtanP2 = N3.frac (34878587589078569642163945485110667761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanP2_exact : (q11EdgeS005G035082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G035082P05AtanP2 = N3.frac (34878587589078569642163945485110667761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4add124392449f97
  have hBridge2 : q11EdgeS005G035082P05AtanP1 = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6a24a9ac1cc58bc
  have hBridge3 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge10 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5905809647209988569 : Int) * (5905809647209988569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (34878587589078569642163945485110667761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P05AtanP1 * (q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (34878587589078569642163945485110667761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34878587589078569642163945485110667761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (34878587589078569642163945485110667761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P05AtanP1 * (q11EdgeS005G035082P05AtanDown ^ 2)) = q11EdgeS005G035082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P05AtanDown ^ 2) 1 q11EdgeS005G035082P05AtanP1 q11EdgeS005G035082P05AtanP2 q11EdgeS005G035082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e622ceb4bfa91a25 : q11EdgeS005G035082P05AtanP3 = N3.frac (205986299064638793130224936069273525501338090296766824009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanP3_exact : (q11EdgeS005G035082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G035082P05AtanP3 = N3.frac (205986299064638793130224936069273525501338090296766824009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e622ceb4bfa91a25
  have hBridge2 : q11EdgeS005G035082P05AtanP2 = N3.frac (34878587589078569642163945485110667761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4add124392449f97
  have hBridge3 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge10 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34878587589078569642163945485110667761 : Int) * (5905809647209988569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (205986299064638793130224936069273525501338090296766824009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P05AtanP2 * (q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (205986299064638793130224936069273525501338090296766824009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205986299064638793130224936069273525501338090296766824009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (205986299064638793130224936069273525501338090296766824009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P05AtanP2 * (q11EdgeS005G035082P05AtanDown ^ 2)) = q11EdgeS005G035082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P05AtanDown ^ 2) 2 q11EdgeS005G035082P05AtanP2 q11EdgeS005G035082P05AtanP3 q11EdgeS005G035082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d2b0cf110396a69 : q11EdgeS005G035082P05AtanP4 = N3.frac (1216515872209025629213109293389176812160806237572813595308514265523324753121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanP4_exact : (q11EdgeS005G035082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G035082P05AtanP4 = N3.frac (1216515872209025629213109293389176812160806237572813595308514265523324753121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d2b0cf110396a69
  have hBridge2 : q11EdgeS005G035082P05AtanP3 = N3.frac (205986299064638793130224936069273525501338090296766824009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e622ceb4bfa91a25
  have hBridge3 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge10 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205986299064638793130224936069273525501338090296766824009 : Int) * (5905809647209988569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1216515872209025629213109293389176812160806237572813595308514265523324753121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P05AtanP3 * (q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (1216515872209025629213109293389176812160806237572813595308514265523324753121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1216515872209025629213109293389176812160806237572813595308514265523324753121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1216515872209025629213109293389176812160806237572813595308514265523324753121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P05AtanP3 * (q11EdgeS005G035082P05AtanDown ^ 2)) = q11EdgeS005G035082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P05AtanDown ^ 2) 3 q11EdgeS005G035082P05AtanP3 q11EdgeS005G035082P05AtanP4 q11EdgeS005G035082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ba46b989b8e97501 : q11EdgeS005G035082P05AtanP5 = N3.frac (7184511174076137188647986044525939159207390792028925895819966650747350854629224159317157073849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanP5_exact : (q11EdgeS005G035082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G035082P05AtanP5 = N3.frac (7184511174076137188647986044525939159207390792028925895819966650747350854629224159317157073849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ba46b989b8e97501
  have hBridge2 : q11EdgeS005G035082P05AtanP4 = N3.frac (1216515872209025629213109293389176812160806237572813595308514265523324753121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d2b0cf110396a69
  have hBridge3 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge10 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1216515872209025629213109293389176812160806237572813595308514265523324753121 : Int) * (5905809647209988569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7184511174076137188647986044525939159207390792028925895819966650747350854629224159317157073849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P05AtanP4 * (q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (7184511174076137188647986044525939159207390792028925895819966650747350854629224159317157073849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7184511174076137188647986044525939159207390792028925895819966650747350854629224159317157073849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7184511174076137188647986044525939159207390792028925895819966650747350854629224159317157073849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P05AtanP4 * (q11EdgeS005G035082P05AtanDown ^ 2)) = q11EdgeS005G035082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P05AtanDown ^ 2) 4 q11EdgeS005G035082P05AtanP4 q11EdgeS005G035082P05AtanP5 q11EdgeS005G035082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a6e2876b5737c797 : q11EdgeS005G035082P05AtanP6 = N3.frac (42430355402346812541621492814174536662404049660686424425223606776672262315581125634725248986146953452388778832081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanP6_exact : (q11EdgeS005G035082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G035082P05AtanP6 = N3.frac (42430355402346812541621492814174536662404049660686424425223606776672262315581125634725248986146953452388778832081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a6e2876b5737c797
  have hBridge2 : q11EdgeS005G035082P05AtanP5 = N3.frac (7184511174076137188647986044525939159207390792028925895819966650747350854629224159317157073849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ba46b989b8e97501
  have hBridge3 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2430187163 : Int) * (2430187163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5905809647209988569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G035082P05AtanDown ^ 2) = (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanDown) := pow_two q11EdgeS005G035082P05AtanDown
  have hBridge10 : (q11EdgeS005G035082P05AtanDown ^ 2) = N3.frac (5905809647209988569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7184511174076137188647986044525939159207390792028925895819966650747350854629224159317157073849 : Int) * (5905809647209988569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (42430355402346812541621492814174536662404049660686424425223606776672262315581125634725248986146953452388778832081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G035082P05AtanP5 * (q11EdgeS005G035082P05AtanDown ^ 2)) = N3.frac (42430355402346812541621492814174536662404049660686424425223606776672262315581125634725248986146953452388778832081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42430355402346812541621492814174536662404049660686424425223606776672262315581125634725248986146953452388778832081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (42430355402346812541621492814174536662404049660686424425223606776672262315581125634725248986146953452388778832081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082P05AtanP5 * (q11EdgeS005G035082P05AtanDown ^ 2)) = q11EdgeS005G035082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082P05AtanDown ^ 2) 5 q11EdgeS005G035082P05AtanP5 q11EdgeS005G035082P05AtanP6 q11EdgeS005G035082P05AtanP5_exact hBridge19
def q11EdgeS005G035082P05AtanSeries : QI := ⟨((341730329415851777052074328199995064288404375389471148477715519092735680531977052090644583201221222440453393537789378219551393321615870779423057077676386296477 : Rat) / (45045 * 2 ^ 520)), ((341730329556470940501058198262579826082413342386619466242627584975851234217302320045335962937614181928114770211455152346638083173662727911328678467093146361187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G035082P05AtanShifted : QI := ⟨((3644797390242594482113996476087141606499337036860939045278645599532253477878933750210655800102341243755167156458479709163552744217314703285174784676854550719848322077192347149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3644797390256004970601069294906489758317170812237427699914724794457377717404871676929720910540930375716562618083317679378018744030268281507658208037570797924175657158709879283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G035082P05AtanPositive : QI := ⟨((19516575588204491959371899332958908698612262001694498857973057532215239436779829975678885037158956975770114207914535415032210471429463813899445563941044146219309262573436132877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19516575588217902447932697091744597705697467842017787114514936047622368603026905332235895321027070390393868120193783561626107316585680363821234082962315097188680189417585385971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G035082P05AtanValue : QI := ⟨((-1455321754309 : Rat) / 1099511627776), ((-1455321754307 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_60fb707777e8401f : q11EdgeS005G035082P05AtanSeries.lo = N3.frac (341730329415851777052074328199995064288404375389471148477715519092735680531977052090644583201221222440453393537789378219551393321615870779423057077676386296477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53528356b2b64e67 : q11EdgeS005G035082P05AtanSeries.hi = N3.frac (341730329556470940501058198262579826082413342386619466242627584975851234217302320045335962937614181928114770211455152346638083173662727911328678467093146361187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanSeries_exact : atser q11EdgeS005G035082P05AtanRatio = q11EdgeS005G035082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G035082P05AtanRatio q11EdgeS005G035082P05AtanDown q11EdgeS005G035082P05AtanUp q11EdgeS005G035082P05AtanH0 q11EdgeS005G035082P05AtanP6 q11EdgeS005G035082P05AtanSeries
    q11EdgeS005G035082P05AtanDown_exact q11EdgeS005G035082P05AtanUp_exact q11EdgeS005G035082P05AtanH0_exact q11EdgeS005G035082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P05AtanDown = N3.frac (2430187163) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G035082P05AtanUp = N3.frac (607546791) (274877906944) := by simp only [q11EdgeS005G035082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G035082P05AtanH0 = N3.frac (8947481257597410598260020172102568467571885016844567562944419320634992259002632284966905958673730947969261315749075806616413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73e4358e7c19d473
  have hBridge7 : q11EdgeS005G035082P05AtanP6 = N3.frac (42430355402346812541621492814174536662404049660686424425223606776672262315581125634725248986146953452388778832081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a6e2876b5737c797
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2430187163 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G035082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2430187163 : Int) * (8947481257597410598260020172102568467571885016844567562944419320634992259002632284966905958673730947969261315749075806616413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (21744054093396323457931651158364712609221776747647706857753722315496339196432568162135932740597109455070719768125893754353077337706319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanH0) = N3.frac (21744054093396323457931651158364712609221776747647706857753722315496339196432568162135932740597109455070719768125893754353077337706319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2430187163 : Int) * (42430355402346812541621492814174536662404049660686424425223606776672262315581125634725248986146953452388778832081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (103113705020310923912615955041903703438447186204614654406548062593228739737493906402599527118113091111553742002969378776203 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanP6) = N3.frac (103113705020310923912615955041903703438447186204614654406548062593228739737493906402599527118113091111553742002969378776203) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (103113705020310923912615955041903703438447186204614654406548062593228739737493906402599527118113091111553742002969378776203 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (103113705020310923912615955041903703438447186204614654406548062593228739737493906402599527118113091111553742002969378776203 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanP6) / (13 : Rat)) = N3.frac (103113705020310923912615955041903703438447186204614654406548062593228739737493906402599527118113091111553742002969378776203) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((21744054093396323457931651158364712609221776747647706857753722315496339196432568162135932740597109455070719768125893754353077337706319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (103113705020310923912615955041903703438447186204614654406548062593228739737493906402599527118113091111553742002969378776203 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (341730329415851777052074328199995064288404375389471148477715519092735680531977052090644583201221222440453393537789378219551393321615870779423057077676386296477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanH0) - ((q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanP6) / (13 : Rat))) = N3.frac (341730329415851777052074328199995064288404375389471148477715519092735680531977052090644583201221222440453393537789378219551393321615870779423057077676386296477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((21744054093396323457931651158364712609221776747647706857753722315496339196432568162135932740597109455070719768125893754353077337706319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (103113705020310923912615955041903703438447186204614654406548062593228739737493906402599527118113091111553742002969378776203 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (341730329415851777052074328199995778866380166144173862906283959485400508970977450070199620579294993515619774370560748234274321845337273846855137655471305383267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanH0) + ((q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanP6) / (13 : Rat))) = N3.frac (341730329415851777052074328199995778866380166144173862906283959485400508970977450070199620579294993515619774370560748234274321845337273846855137655471305383267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((607546791 : Int) * 1099511627776 - (2430187163 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082P05AtanUp - q11EdgeS005G035082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((341730329415851777052074328199995778866380166144173862906283959485400508970977450070199620579294993515619774370560748234274321845337273846855137655471305383267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (341730329556470940501058198262579826082413342386619466242627584975851234217302320045335962937614181928114770211455152346638083173662727911328678467093146361187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanH0) + ((q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P05AtanUp - q11EdgeS005G035082P05AtanDown)) = N3.frac (341730329556470940501058198262579826082413342386619466242627584975851234217302320045335962937614181928114770211455152346638083173662727911328678467093146361187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G035082P05AtanSeries.lo = N3.frac (341730329415851777052074328199995064288404375389471148477715519092735680531977052090644583201221222440453393537789378219551393321615870779423057077676386296477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60fb707777e8401f
  have hBridge52 : q11EdgeS005G035082P05AtanSeries.hi = N3.frac (341730329556470940501058198262579826082413342386619466242627584975851234217302320045335962937614181928114770211455152346638083173662727911328678467093146361187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53528356b2b64e67
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (341730329415851777052074328199995064288404375389471148477715519092735680531977052090644583201221222440453393537789378219551393321615870779423057077676386296477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (341730329415851777052074328199995064288404375389471148477715519092735680531977052090644583201221222440453393537789378219551393321615870779423057077676386296477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanH0) - ((q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanP6) / (13 : Rat))) = q11EdgeS005G035082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (341730329556470940501058198262579826082413342386619466242627584975851234217302320045335962937614181928114770211455152346638083173662727911328678467093146361187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (341730329556470940501058198262579826082413342386619466242627584975851234217302320045335962937614181928114770211455152346638083173662727911328678467093146361187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanH0) + ((q11EdgeS005G035082P05AtanDown * q11EdgeS005G035082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G035082P05AtanUp - q11EdgeS005G035082P05AtanDown)) = q11EdgeS005G035082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f9b6d78d0c676a42 : q11EdgeS005G035082P05AtanShifted.lo = N3.frac (3644797390242594482113996476087141606499337036860939045278645599532253477878933750210655800102341243755167156458479709163552744217314703285174784676854550719848322077192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d746a53864af531 : q11EdgeS005G035082P05AtanShifted.hi = N3.frac (3644797390256004970601069294906489758317170812237427699914724794457377717404871676929720910540930375716562618083317679378018744030268281507658208037570797924175657158709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanShifted_exact : atanS q11EdgeS005G035082P05AtanReduced = q11EdgeS005G035082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G035082P05AtanReduced q11EdgeS005G035082P05AtanRatio q11EdgeS005G035082P05AtanIndex q11EdgeS005G035082P05AtanSeries q11EdgeS005G035082P05AtanShifted
    q11EdgeS005G035082P05AtanIndex_exact q11EdgeS005G035082P05AtanRatio_exact q11EdgeS005G035082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082P05AtanSeries.lo = N3.frac (341730329415851777052074328199995064288404375389471148477715519092735680531977052090644583201221222440453393537789378219551393321615870779423057077676386296477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60fb707777e8401f
  have hBridge9 : q11EdgeS005G035082P05AtanSeries.hi = N3.frac (341730329556470940501058198262579826082413342386619466242627584975851234217302320045335962937614181928114770211455152346638083173662727911328678467093146361187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53528356b2b64e67
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (341730329415851777052074328199995064288404375389471148477715519092735680531977052090644583201221222440453393537789378219551393321615870779423057077676386296477 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3644797390242594482113996476087141606499337036860939045278645599532253477878933750210655800102341243755167156458479709163552744217314703285174784676854550719848322077192347149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G035082P05AtanSeries.lo) = N3.frac (3644797390242594482113996476087141606499337036860939045278645599532253477878933750210655800102341243755167156458479709163552744217314703285174784676854550719848322077192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (341730329556470940501058198262579826082413342386619466242627584975851234217302320045335962937614181928114770211455152346638083173662727911328678467093146361187 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3644797390256004970601069294906489758317170812237427699914724794457377717404871676929720910540930375716562618083317679378018744030268281507658208037570797924175657158709879283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G035082P05AtanSeries.hi) = N3.frac (3644797390256004970601069294906489758317170812237427699914724794457377717404871676929720910540930375716562618083317679378018744030268281507658208037570797924175657158709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G035082P05AtanShifted.lo = N3.frac (3644797390242594482113996476087141606499337036860939045278645599532253477878933750210655800102341243755167156458479709163552744217314703285174784676854550719848322077192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9b6d78d0c676a42
  have hBridge21 : q11EdgeS005G035082P05AtanShifted.hi = N3.frac (3644797390256004970601069294906489758317170812237427699914724794457377717404871676929720910540930375716562618083317679378018744030268281507658208037570797924175657158709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d746a53864af531
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3644797390242594482113996476087141606499337036860939045278645599532253477878933750210655800102341243755167156458479709163552744217314703285174784676854550719848322077192347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3644797390242594482113996476087141606499337036860939045278645599532253477878933750210655800102341243755167156458479709163552744217314703285174784676854550719848322077192347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G035082P05AtanSeries.lo) = q11EdgeS005G035082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3644797390256004970601069294906489758317170812237427699914724794457377717404871676929720910540930375716562618083317679378018744030268281507658208037570797924175657158709879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3644797390256004970601069294906489758317170812237427699914724794457377717404871676929720910540930375716562618083317679378018744030268281507658208037570797924175657158709879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G035082P05AtanSeries.hi) = q11EdgeS005G035082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G035082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_32d8676d3cd338c0 : q11EdgeS005G035082P05AtanPositive.lo = N3.frac (19516575588204491959371899332958908698612262001694498857973057532215239436779829975678885037158956975770114207914535415032210471429463813899445563941044146219309262573436132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e6497f176cf43f3 : q11EdgeS005G035082P05AtanPositive.hi = N3.frac (19516575588217902447932697091744597705697467842017787114514936047622368603026905332235895321027070390393868120193783561626107316585680363821234082962315097188680189417585385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082P05AtanPositive_exact : atanP q11EdgeS005G035082P05AtanMagnitude = q11EdgeS005G035082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082P05AtanMagnitude q11EdgeS005G035082P05AtanReduced q11EdgeS005G035082P05AtanShifted q11EdgeS005G035082P05AtanPositive
    q11EdgeS005G035082P05AtanReduced_exact q11EdgeS005G035082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P05AtanMagnitude = N3.frac (127858433978630376803) (32265035006875000000) := by simp only [q11EdgeS005G035082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (32265035006875000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 32265035006875000000 < (127858433978630376803 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G035082P05AtanShifted.lo = N3.frac (3644797390242594482113996476087141606499337036860939045278645599532253477878933750210655800102341243755167156458479709163552744217314703285174784676854550719848322077192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9b6d78d0c676a42
  have hBridge24 : q11EdgeS005G035082P05AtanShifted.hi = N3.frac (3644797390256004970601069294906489758317170812237427699914724794457377717404871676929720910540930375716562618083317679378018744030268281507658208037570797924175657158709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d746a53864af531
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3644797390256004970601069294906489758317170812237427699914724794457377717404871676929720910540930375716562618083317679378018744030268281507658208037570797924175657158709879283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19516575588204491959371899332958908698612262001694498857973057532215239436779829975678885037158956975770114207914535415032210471429463813899445563941044146219309262573436132877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P05AtanShifted.hi) = N3.frac (19516575588204491959371899332958908698612262001694498857973057532215239436779829975678885037158956975770114207914535415032210471429463813899445563941044146219309262573436132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3644797390242594482113996476087141606499337036860939045278645599532253477878933750210655800102341243755167156458479709163552744217314703285174784676854550719848322077192347149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19516575588217902447932697091744597705697467842017787114514936047622368603026905332235895321027070390393868120193783561626107316585680363821234082962315097188680189417585385971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P05AtanShifted.lo) = N3.frac (19516575588217902447932697091744597705697467842017787114514936047622368603026905332235895321027070390393868120193783561626107316585680363821234082962315097188680189417585385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082P05AtanPositive.lo = N3.frac (19516575588204491959371899332958908698612262001694498857973057532215239436779829975678885037158956975770114207914535415032210471429463813899445563941044146219309262573436132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32d8676d3cd338c0
  have hBridge46 : q11EdgeS005G035082P05AtanPositive.hi = N3.frac (19516575588217902447932697091744597705697467842017787114514936047622368603026905332235895321027070390393868120193783561626107316585680363821234082962315097188680189417585385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e6497f176cf43f3
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19516575588204491959371899332958908698612262001694498857973057532215239436779829975678885037158956975770114207914535415032210471429463813899445563941044146219309262573436132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19516575588204491959371899332958908698612262001694498857973057532215239436779829975678885037158956975770114207914535415032210471429463813899445563941044146219309262573436132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082P05AtanShifted.hi) = q11EdgeS005G035082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19516575588217902447932697091744597705697467842017787114514936047622368603026905332235895321027070390393868120193783561626107316585680363821234082962315097188680189417585385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19516575588217902447932697091744597705697467842017787114514936047622368603026905332235895321027070390393868120193783561626107316585680363821234082962315097188680189417585385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082P05AtanShifted.lo) = q11EdgeS005G035082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082P05AtanValue_exact : atanI q11EdgeS005G035082P05AtanArgument = q11EdgeS005G035082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G035082P05AtanArgument q11EdgeS005G035082P05AtanMagnitude q11EdgeS005G035082P05AtanPositive q11EdgeS005G035082P05AtanValue
    q11EdgeS005G035082P05AtanMagnitude_exact q11EdgeS005G035082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P05AtanArgument = N3.frac (-127858433978630376803) (32265035006875000000) := by simp only [q11EdgeS005G035082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (32265035006875000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-127858433978630376803 : Int) * 1 < (0 : Int) * 32265035006875000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G035082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G035082P05AtanPositive.lo = N3.frac (19516575588204491959371899332958908698612262001694498857973057532215239436779829975678885037158956975770114207914535415032210471429463813899445563941044146219309262573436132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32d8676d3cd338c0
  have hBridge10 : q11EdgeS005G035082P05AtanPositive.hi = N3.frac (19516575588217902447932697091744597705697467842017787114514936047622368603026905332235895321027070390393868120193783561626107316585680363821234082962315097188680189417585385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e6497f176cf43f3
  have hBridge11 : (-q11EdgeS005G035082P05AtanPositive.hi) = N3.frac (-19516575588217902447932697091744597705697467842017787114514936047622368603026905332235895321027070390393868120193783561626107316585680363821234082962315097188680189417585385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (19516575588217902447932697091744597705697467842017787114514936047622368603026905332235895321027070390393868120193783561626107316585680363821234082962315097188680189417585385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1455321754309 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-19516575588217902447932697091744597705697467842017787114514936047622368603026905332235895321027070390393868120193783561626107316585680363821234082962315097188680189417585385971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13365572323420495881212445076439512575913965651587674342543916980118761329115355114269150132588642977526073150910065430722151683484476739297831064447726860386682871556555669504 rfl
  have hInt14 : (-19516575588217902447932697091744597705697467842017787114514936047622368603026905332235895321027070390393868120193783561626107316585680363821234082962315097188680189417585385971 : Int) * 1099511627776 < ((-1455321754309 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1379415669847675172261967912920407805245898444813311001683568987470273356789501418202539998293392298360095917742528909138867448626464013710887288078617331613317128443444330495 rfl
  have hBridge15 : (rdn (-q11EdgeS005G035082P05AtanPositive.hi)) = N3.frac (-1455321754309) 1099511627776 := root129_rdn_cert (-1455321754309 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G035082P05AtanPositive.lo) = N3.frac (-19516575588204491959371899332958908698612262001694498857973057532215239436779829975678885037158956975770114207914535415032210471429463813899445563941044146219309262573436132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (19516575588204491959371899332958908698612262001694498857973057532215239436779829975678885037158956975770114207914535415032210471429463813899445563941044146219309262573436132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1455321754307 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-19516575588204491959371899332958908698612262001694498857973057532215239436779829975678885037158956975770114207914535415032210471429463813899445563941044146219309262573436132877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13365572436906496131323557401043462816634710586412616186451315947937268930544470741598674216851874387444348009144061335603812361429996024595074380597895561527042802835100008447 rfl
  have hInt19 : (-19516575588204491959371899332958908698612262001694498857973057532215239436779829975678885037158956975770114207914535415032210471429463813899445563941044146219309262573436132877 : Int) * 1099511627776 ≤ (-1455321754307 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1379415556361674922150855588316457564525153509988369157776170019651765755360385790873015914030160888441821059508533004257206770680944728413643971928448630472957197164899991552 rfl
  have hBridge20 : (rup (-q11EdgeS005G035082P05AtanPositive.lo)) = N3.frac (-1455321754307) 1099511627776 := root129_rup_cert (-1455321754307 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G035082P05AtanValue.lo = N3.frac (-1455321754309) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G035082P05AtanValue.hi = N3.frac (-1455321754307) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1455321754309 : Int) * 1099511627776 = (-1455321754309 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G035082P05AtanPositive.hi)) = q11EdgeS005G035082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1455321754307 : Int) * 1099511627776 = (-1455321754307 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G035082P05AtanPositive.lo)) = q11EdgeS005G035082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G035082P05 : EV := ⟨⟨((700654548801 : Rat) / 1099511627776), ((700654548803 : Rat) / 1099511627776)⟩, ⟨((54954168705 : Rat) / 2199023255552), ((54954168707 : Rat) / 2199023255552)⟩, ⟨((-1455321754309 : Rat) / 1099511627776), ((-1455321754307 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G035082P05AtU_exact : edge q11EdgeS005G035082P05U q11EdgeS005G035082Y = q11EdgeS005G035082P05 := by
  refine q11Edge082_exact q11EdgeS005G035082P05U q11EdgeS005G035082Y q11EdgeS005G035082P05LogArgument q11EdgeS005G035082P05AtanArgument q11EdgeS005G035082P05LogValue q11EdgeS005G035082P05AtanValue q11EdgeS005G035082P05
    q11EdgeS005G035082P05LogArgument_exact q11EdgeS005G035082P05AtanArgument_exact q11EdgeS005G035082P05LogValue_exact q11EdgeS005G035082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G035082P05U = N3.frac (-127858433978630376803) (128612096643221202500) := by simp only [q11EdgeS005G035082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-127858433978630376803 : Int) * 1 < (0 : Int) * 128612096643221202500 := by decide +kernel
  have hBridge19 : q11EdgeS005G035082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 51444838657288481 ≤ (12906014002750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G035082P05LogValue.lo = N3.frac (54954168705) (1099511627776) := by simp only [q11EdgeS005G035082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G035082P05LogValue.hi = N3.frac (54954168707) (1099511627776) := by simp only [q11EdgeS005G035082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (54954168705 : Int) * (2199023255552 : Int) = (54954168705 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.lo) = N3.frac (54954168705) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (54954168707 : Int) * (2199023255552 : Int) = (54954168707 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.hi) = N3.frac (54954168707) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G035082P05AtanValue.lo = N3.frac (-1455321754309) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G035082P05AtanValue.hi = N3.frac (-1455321754307) (1099511627776) := by simp only [q11EdgeS005G035082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((54954168707 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2144069086845 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2144069086845) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (56564198292748947950724448256000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-127858433978630376803 : Int) * (-2144069086845 : Int) * (56564198292748947950724448256000 : Int) = (54827463157198750447157296091307 : Int) * 128612096643221202500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.hi) - (1 : Rat))) = N3.frac (54827463157198750447157296091307) (56564198292748947950724448256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12906014002750000 : Int) * (-1455321754309 : Int) * (3535262393296809246920278016 : Int) = (-1173900183726165571896859375 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G035082Y * q11EdgeS005G035082P05AtanValue.lo) = N3.frac (-1173900183726165571896859375) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (56564198292748947950724448256000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (56564198292748947950724448256000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((54827463157198750447157296091307 : Int) * 3535262393296809246920278016 + (-1173900183726165571896859375 : Int) * 56564198292748947950724448256000) * (56564198292748947950724448256000 : Int) = (36045060217580101296807546091307 : Int) * 56564198292748947950724448256000 * 3535262393296809246920278016 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P05AtanValue.lo)) = N3.frac (36045060217580101296807546091307) (56564198292748947950724448256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((54954168705 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2144069086847 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2144069086847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (128612096643221202500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-127858433978630376803 : Int) * (-2144069086847 : Int) * (282820991463744739753622241280000 : Int) = (274137315786249469103743741210141 : Int) * 128612096643221202500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.lo) - (1 : Rat))) = N3.frac (274137315786249469103743741210141) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (12906014002750000 : Int) * (-1455321754307 : Int) * (3535262393296809246920278016 : Int) = (-1173900183724552320146515625 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G035082Y * q11EdgeS005G035082P05AtanValue.hi) = N3.frac (-1173900183724552320146515625) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (282820991463744739753622241280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((274137315786249469103743741210141 : Int) * 3535262393296809246920278016 + (-1173900183724552320146515625 : Int) * 282820991463744739753622241280000) * (282820991463744739753622241280000 : Int) = (180225301088285283492022491210141 : Int) * 282820991463744739753622241280000 * 3535262393296809246920278016 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P05AtanValue.hi)) = N3.frac (180225301088285283492022491210141) (282820991463744739753622241280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (56564198292748947950724448256000 : Nat) := by decide +kernel
  have hInt79 : (700654548801 : Int) * 56564198292748947950724448256000 ≤ (36045060217580101296807546091307 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (36045060217580101296807546091307 : Int) * 1099511627776 < ((700654548801 : Int)+1) * 56564198292748947950724448256000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P05AtanValue.lo))) = N3.frac (700654548801) 1099511627776 := root129_rdn_cert (700654548801 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (282820991463744739753622241280000 : Nat) := by decide +kernel
  have hInt83 : ((700654548803 : Int)-1) * 282820991463744739753622241280000 < (180225301088285283492022491210141 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (180225301088285283492022491210141 : Int) * 1099511627776 ≤ (700654548803 : Int) * 282820991463744739753622241280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P05AtanValue.hi))) = N3.frac (700654548803) 1099511627776 := root129_rup_cert (700654548803 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G035082P05.g.lo = N3.frac (700654548801) (1099511627776) := by simp only [q11EdgeS005G035082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (700654548801 : Int) * 1099511627776 = (700654548801 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P05AtanValue.lo))) = q11EdgeS005G035082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G035082P05.g.hi = N3.frac (700654548803) (1099511627776) := by simp only [q11EdgeS005G035082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (700654548803 : Int) * 1099511627776 = (700654548803 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G035082Y * q11EdgeS005G035082P05AtanValue.hi))) = q11EdgeS005G035082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G035082P05.l.lo = N3.frac (54954168705) (2199023255552) := by simp only [q11EdgeS005G035082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (54954168705 : Int) * 2199023255552 = (54954168705 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.lo) = q11EdgeS005G035082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G035082P05.l.hi = N3.frac (54954168707) (2199023255552) := by simp only [q11EdgeS005G035082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (54954168707 : Int) * 2199023255552 = (54954168707 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G035082P05LogValue.hi) = q11EdgeS005G035082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G035082P05.a.lo = N3.frac (-1455321754309) (1099511627776) := by simp only [q11EdgeS005G035082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1455321754309 : Int) * 1099511627776 = (-1455321754309 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G035082P05AtanValue.lo = q11EdgeS005G035082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G035082P05.a.hi = N3.frac (-1455321754307) (1099511627776) := by simp only [q11EdgeS005G035082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1455321754307 : Int) * 1099511627776 = (-1455321754307 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G035082P05AtanValue.hi = q11EdgeS005G035082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G035082P05_exact : edge (q11EdgeS005G035082X - pinnedEdge 5) q11EdgeS005G035082Y = q11EdgeS005G035082P05 := by
  rw [q11EdgeS005G035082P05U_exact]
  exact q11EdgeS005G035082P05AtU_exact

end Li2Lean.P0.Q11Data
end
