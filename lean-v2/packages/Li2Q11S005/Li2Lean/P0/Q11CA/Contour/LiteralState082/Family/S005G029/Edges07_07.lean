/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G029.Coordinates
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

def q11EdgeS005G029082P07U : Rat := ((-266796847883149733 : Rat) / 240545579425305625)
def q11EdgeS005G029082P07LogArgument : Rat := ((89610339455450869855013715397971289 : Rat) / 57862175781056016816048624656640625)
def q11EdgeS005G029082P07AtanArgument : Rat := ((-266796847883149733 : Rat) / 135756331031250000)
theorem q11EdgeS005G029082P07U_exact : q11EdgeS005G029082X - pinnedEdge 7 = q11EdgeS005G029082P07U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (240545579425305625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 32 - (36 : Int) * 1924364635402445000) * (240545579425305625 : Int) = (-266796847883149733 : Int) * 1924364635402445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X - pinnedEdge 7) = N3.frac (-266796847883149733) (240545579425305625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082P07U = N3.frac (-266796847883149733) (240545579425305625) := by simp only [q11EdgeS005G029082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (240545579425305625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (240545579425305625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-266796847883149733 : Int) * 240545579425305625 = (-266796847883149733 : Int) * 240545579425305625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X - pinnedEdge 7) = q11EdgeS005G029082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082P07LogArgument_exact : q11EdgeS005G029082P07U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082P07LogArgument := by
  have hBridge1 : q11EdgeS005G029082P07U = N3.frac (-266796847883149733) (240545579425305625) := by simp only [q11EdgeS005G029082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (240545579425305625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (240545579425305625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (57862175781056016816048624656640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-266796847883149733 : Int) * (-266796847883149733 : Int) * (57862175781056016816048624656640625 : Int) = (71180558040384538166537152897971289 : Int) * 240545579425305625 * 240545579425305625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P07U * q11EdgeS005G029082P07U) = N3.frac (71180558040384538166537152897971289) (57862175781056016816048624656640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07U ^ 2) = (q11EdgeS005G029082P07U * q11EdgeS005G029082P07U) := pow_two q11EdgeS005G029082P07U
  have hBridge8 : (q11EdgeS005G029082P07U ^ 2) = N3.frac (71180558040384538166537152897971289) (57862175781056016816048624656640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (217210129650000 : Int) * (217210129650000 : Int) * (148127169999503403049084479121 : Int) = (47180240422569809122500000000 : Int) * 384872927080489 * 384872927080489 := by decide +kernel
  have hBridge14 : (q11EdgeS005G029082Y * q11EdgeS005G029082Y) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G029082Y ^ 2) = (q11EdgeS005G029082Y * q11EdgeS005G029082Y) := pow_two q11EdgeS005G029082Y
  have hBridge16 : (q11EdgeS005G029082Y ^ 2) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := hBridge15.trans hBridge14
  have hInt17 : (57862175781056016816048624656640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (57862175781056016816048624656640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((71180558040384538166537152897971289 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 57862175781056016816048624656640625) * (57862175781056016816048624656640625 : Int) = (89610339455450869855013715397971289 : Int) * 57862175781056016816048624656640625 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082P07U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (89610339455450869855013715397971289) (57862175781056016816048624656640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082P07LogArgument = N3.frac (89610339455450869855013715397971289) (57862175781056016816048624656640625) := by simp only [q11EdgeS005G029082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (57862175781056016816048624656640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57862175781056016816048624656640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (89610339455450869855013715397971289 : Int) * 57862175781056016816048624656640625 = (89610339455450869855013715397971289 : Int) * 57862175781056016816048624656640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082P07U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082P07AtanArgument_exact : q11EdgeS005G029082P07U / q11EdgeS005G029082Y = q11EdgeS005G029082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G029082P07U = N3.frac (-266796847883149733) (240545579425305625) := by simp only [q11EdgeS005G029082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (240545579425305625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (135756331031250000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-266796847883149733 : Int) * 384872927080489 * (135756331031250000 : Int) = (-266796847883149733 : Int) * 240545579425305625 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P07U / q11EdgeS005G029082Y) = N3.frac (-266796847883149733) (135756331031250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082P07AtanArgument = N3.frac (-266796847883149733) (135756331031250000) := by simp only [q11EdgeS005G029082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (135756331031250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (135756331031250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-266796847883149733 : Int) * 135756331031250000 = (-266796847883149733 : Int) * 135756331031250000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P07U / q11EdgeS005G029082Y) = q11EdgeS005G029082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082P07LogK : Int := 1
def q11EdgeS005G029082P07LogDown : Rat := ((851399112375 : Rat) / 1099511627776)
def q11EdgeS005G029082P07LogUp : Rat := ((106424889047 : Rat) / 137438953472)
def q11EdgeS005G029082P07LogY : Rat := ((-248112515401 : Rat) / 1950910740151)
theorem q11EdgeS005G029082P07LogK_exact : logRed q11EdgeS005G029082P07LogArgument = q11EdgeS005G029082P07LogK := by
  have hBridge1 : q11EdgeS005G029082P07LogArgument = N3.frac (89610339455450869855013715397971289) (57862175781056016816048624656640625) := by simp only [q11EdgeS005G029082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (57862175781056016816048624656640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3465025790861867340718311220884391 : Int) * 89610339455450869855013715397971289 + (5366236805818179151559164397771024 : Int) * 57862175781056016816048624656640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082P07LogArgument.num = (89610339455450869855013715397971289 : Int) ∧ q11EdgeS005G029082P07LogArgument.den = (57862175781056016816048624656640625 : Nat) := N3.canonical hInt2 (-3465025790861867340718311220884391) (5366236805818179151559164397771024) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 116 ≤ 89610339455450869855013715397971289 := by decide +kernel
  have hInt6 : (89610339455450869855013715397971289 : Nat) < 2 ^ (116 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 89610339455450869855013715397971289 = 116 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 115 ≤ 57862175781056016816048624656640625 := by decide +kernel
  have hInt9 : (57862175781056016816048624656640625 : Nat) < 2 ^ (115 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 57862175781056016816048624656640625 = 115 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (57862175781056016816048624656640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (115724351562112033632097249313281250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (89610339455450869855013715397971289 : Int) * 1 * (115724351562112033632097249313281250 : Int) = (89610339455450869855013715397971289 : Int) * 57862175781056016816048624656640625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P07LogArgument / pow2z (1 : Int)) = N3.frac (89610339455450869855013715397971289) (115724351562112033632097249313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (115724351562112033632097249313281250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (89610339455450869855013715397971289 : Int) * 3 ≤ (4 : Int) * 115724351562112033632097249313281250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G029082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (115724351562112033632097249313281250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 115724351562112033632097249313281250 ≤ (89610339455450869855013715397971289 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (116 : Int) - 115 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 89610339455450869855013715397971289 : Int) - (Nat.log2 57862175781056016816048624656640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G029082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G029082P07LogDown_exact : rdn (q11EdgeS005G029082P07LogArgument / pow2z q11EdgeS005G029082P07LogK) = q11EdgeS005G029082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G029082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G029082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P07LogArgument = N3.frac (89610339455450869855013715397971289) (57862175781056016816048624656640625) := by simp only [q11EdgeS005G029082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57862175781056016816048624656640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115724351562112033632097249313281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (89610339455450869855013715397971289 : Int) * 1 * (115724351562112033632097249313281250 : Int) = (89610339455450869855013715397971289 : Int) * 57862175781056016816048624656640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P07LogArgument / pow2z q11EdgeS005G029082P07LogK) = N3.frac (89610339455450869855013715397971289) (115724351562112033632097249313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (115724351562112033632097249313281250 : Nat) := by decide +kernel
  have hInt17 : (851399112375 : Int) * 115724351562112033632097249313281250 ≤ (89610339455450869855013715397971289 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (89610339455450869855013715397971289 : Int) * 1099511627776 < ((851399112375 : Int)+1) * 115724351562112033632097249313281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G029082P07LogArgument / pow2z q11EdgeS005G029082P07LogK)) = N3.frac (851399112375) 1099511627776 := root129_rdn_cert (851399112375 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082P07LogDown = N3.frac (851399112375) (1099511627776) := by simp only [q11EdgeS005G029082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (851399112375 : Int) * 1099511627776 = (851399112375 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G029082P07LogArgument / pow2z q11EdgeS005G029082P07LogK)) = q11EdgeS005G029082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082P07LogUp_exact : rup (q11EdgeS005G029082P07LogArgument / pow2z q11EdgeS005G029082P07LogK) = q11EdgeS005G029082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G029082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G029082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P07LogArgument = N3.frac (89610339455450869855013715397971289) (57862175781056016816048624656640625) := by simp only [q11EdgeS005G029082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (57862175781056016816048624656640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (115724351562112033632097249313281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (89610339455450869855013715397971289 : Int) * 1 * (115724351562112033632097249313281250 : Int) = (89610339455450869855013715397971289 : Int) * 57862175781056016816048624656640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P07LogArgument / pow2z q11EdgeS005G029082P07LogK) = N3.frac (89610339455450869855013715397971289) (115724351562112033632097249313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (115724351562112033632097249313281250 : Nat) := by decide +kernel
  have hInt17 : ((851399112376 : Int)-1) * 115724351562112033632097249313281250 < (89610339455450869855013715397971289 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (89610339455450869855013715397971289 : Int) * 1099511627776 ≤ (851399112376 : Int) * 115724351562112033632097249313281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G029082P07LogArgument / pow2z q11EdgeS005G029082P07LogK)) = N3.frac (851399112376) 1099511627776 := root129_rup_cert (851399112376 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082P07LogUp = N3.frac (106424889047) (137438953472) := by simp only [q11EdgeS005G029082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (851399112376 : Int) * 137438953472 = (106424889047 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G029082P07LogArgument / pow2z q11EdgeS005G029082P07LogK)) = q11EdgeS005G029082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082P07LogY_exact : logCoordinate q11EdgeS005G029082P07LogDown = q11EdgeS005G029082P07LogY := by
  have hBridge1 : q11EdgeS005G029082P07LogDown = N3.frac (851399112375) (1099511627776) := by simp only [q11EdgeS005G029082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((851399112375 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-248112515401 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082P07LogDown - (1 : Rat)) = N3.frac (-248112515401) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((851399112375 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1950910740151 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P07LogDown + (1 : Rat)) = N3.frac (1950910740151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-248112515401 : Int) * 1099511627776 * (1950910740151 : Int) = (-248112515401 : Int) * 1099511627776 * (1950910740151 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082P07LogDown - (1 : Rat)) / (q11EdgeS005G029082P07LogDown + (1 : Rat))) = N3.frac (-248112515401) (1950910740151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082P07LogDown = ((q11EdgeS005G029082P07LogDown - (1 : Rat)) / (q11EdgeS005G029082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082P07LogDown = N3.frac (-248112515401) (1950910740151) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-248112515401 : Int) * 1950910740151 = (-248112515401 : Int) * 1950910740151 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082P07LogDown = q11EdgeS005G029082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082P07LogH0 : Rat := ((2782500584921718121855454676038303877837510724051660802658562261487021863004552852060526014062191574107080624291487366100926508 : Rat) / 2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465)
def q11EdgeS005G029082P07LogH1 : Rat := ((244750909522751280291218835797020424679427825178039985334109562587485190098075074574324212155187828643 : Rat) / 727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465)
def q11EdgeS005G029082P07LogH2 : Rat := ((38655339370626097269044465815007950003476680228431344694163456601511690101088 : Rat) / 191041463579550628553800552138133924547127182995255133281025751081996388409465)
def q11EdgeS005G029082P07LogH3 : Rat := ((1452397529906548810070739531450055318427596992962639 : Rat) / 10038823833133550672217003397642801031624534128001493)
def q11EdgeS005G029082P07LogH4 : Rat := ((42420618259089252238248020 : Rat) / 376799218887615741706777299)
def q11EdgeS005G029082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P07LogP1 : Rat := ((61559820298611462190801 : Rat) / 3806052716036522643502801)
def q11EdgeS005G029082P07LogP2 : Rat := ((3789611475197335813973835783368175158529021601 : Rat) / 14486037277248990869000004902803464692098894845601)
def q11EdgeS005G029082P07LogP3 : Rat := ((233287801414703880931497660528517860149025944196535918126686512492401 : Rat) / 55134621523679835080461919808985259609560514572945204410108441870706028401)
def q11EdgeS005G029082P07LogP4 : Rat := ((14361155132947327755166368292312017783170306338782707050165863931425367353347039770324603201 : Rat) / 209845275997847356748995385923232880271502426627575570941859024483552638169536170230270445629051201)
def q11EdgeS005G029082P07LogP5 : Rat := ((884070129264719099087374372613325570579996314504231940979390626076853216640613859043945570199726331638194477354001 : Rat) / 798682182659040646513951081260619519367327717196079963913257546368538331386807120910088068046169003276222873775576815914001)
def q11EdgeS005G029082P07LogP6 : Rat := ((54423198288906314069329150582330647698669895703415927145896292537653895475530368078796765006112790910115327780962469565723274633082744801 : Rat) / 3039826490559419739248114577101384151498838973969825302241805005818834243393489168588684576132789337123004095680864454099743119800653575843018616801)
theorem q11EdgeS005G029082P07LogH6_exact : hsum (q11EdgeS005G029082P07LogY ^ 2) 6 0 = q11EdgeS005G029082P07LogH6 := by
  have hBridge1 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge8 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082P07LogH5_exact : hsum (q11EdgeS005G029082P07LogY ^ 2) 5 1 = q11EdgeS005G029082P07LogH5 := by
  have hBridge1 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge8 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61559820298611462190801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3806052716036522643502801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH6)) = q11EdgeS005G029082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P07LogY ^ 2) 5 0 q11EdgeS005G029082P07LogH6 q11EdgeS005G029082P07LogH5 q11EdgeS005G029082P07LogH6_exact hBridge32
theorem q11EdgeS005G029082P07LogH4_exact : hsum (q11EdgeS005G029082P07LogY ^ 2) 4 2 = q11EdgeS005G029082P07LogH4 := by
  have hBridge1 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge8 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P07LogH4 = N3.frac (42420618259089252238248020) (376799218887615741706777299) := by simp only [q11EdgeS005G029082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41866579876401749078530811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61559820298611462190801 : Int) * (1 : Int) * (41866579876401749078530811 : Int) = (61559820298611462190801 : Int) * 3806052716036522643502801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH5) = N3.frac (61559820298611462190801) (41866579876401749078530811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41866579876401749078530811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (376799218887615741706777299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41866579876401749078530811 + (61559820298611462190801 : Int) * 9) * (376799218887615741706777299 : Int) = (42420618259089252238248020 : Int) * 9 * 41866579876401749078530811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH5)) = N3.frac (42420618259089252238248020) (376799218887615741706777299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (376799218887615741706777299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (376799218887615741706777299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42420618259089252238248020 : Int) * 376799218887615741706777299 = (42420618259089252238248020 : Int) * 376799218887615741706777299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH5)) = q11EdgeS005G029082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P07LogY ^ 2) 4 1 q11EdgeS005G029082P07LogH5 q11EdgeS005G029082P07LogH4 q11EdgeS005G029082P07LogH5_exact hBridge32
theorem q11EdgeS005G029082P07LogH3_exact : hsum (q11EdgeS005G029082P07LogY ^ 2) 3 3 = q11EdgeS005G029082P07LogH3 := by
  have hBridge1 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge8 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P07LogH3 = N3.frac (1452397529906548810070739531450055318427596992962639) (10038823833133550672217003397642801031624534128001493) := by simp only [q11EdgeS005G029082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P07LogH4 = N3.frac (42420618259089252238248020) (376799218887615741706777299) := by simp only [q11EdgeS005G029082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (376799218887615741706777299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1434117690447650096031000485377543004517790589714499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61559820298611462190801 : Int) * (42420618259089252238248020 : Int) * (1434117690447650096031000485377543004517790589714499 : Int) = (2611405636985530577105578010358901987115200464020 : Int) * 3806052716036522643502801 * 376799218887615741706777299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH4) = N3.frac (2611405636985530577105578010358901987115200464020) (1434117690447650096031000485377543004517790589714499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1434117690447650096031000485377543004517790589714499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10038823833133550672217003397642801031624534128001493 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1434117690447650096031000485377543004517790589714499 + (2611405636985530577105578010358901987115200464020 : Int) * 7) * (10038823833133550672217003397642801031624534128001493 : Int) = (1452397529906548810070739531450055318427596992962639 : Int) * 7 * 1434117690447650096031000485377543004517790589714499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH4)) = N3.frac (1452397529906548810070739531450055318427596992962639) (10038823833133550672217003397642801031624534128001493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10038823833133550672217003397642801031624534128001493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10038823833133550672217003397642801031624534128001493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1452397529906548810070739531450055318427596992962639 : Int) * 10038823833133550672217003397642801031624534128001493 = (1452397529906548810070739531450055318427596992962639 : Int) * 10038823833133550672217003397642801031624534128001493 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH4)) = q11EdgeS005G029082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P07LogY ^ 2) 3 2 q11EdgeS005G029082P07LogH4 q11EdgeS005G029082P07LogH3 q11EdgeS005G029082P07LogH4_exact hBridge32
theorem q11EdgeS005G029082P07LogH2_exact : hsum (q11EdgeS005G029082P07LogY ^ 2) 2 4 = q11EdgeS005G029082P07LogH2 := by
  have hBridge1 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge8 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P07LogH2 = N3.frac (38655339370626097269044465815007950003476680228431344694163456601511690101088) (191041463579550628553800552138133924547127182995255133281025751081996388409465) := by simp only [q11EdgeS005G029082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P07LogH3 = N3.frac (1452397529906548810070739531450055318427596992962639) (10038823833133550672217003397642801031624534128001493) := by simp only [q11EdgeS005G029082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10038823833133550672217003397642801031624534128001493 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38208292715910125710760110427626784909425436599051026656205150216399277681893 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61559820298611462190801 : Int) * (1452397529906548810070739531450055318427596992962639 : Int) * (38208292715910125710760110427626784909425436599051026656205150216399277681893 : Int) = (89409330943194311656871077476233018810248725876063607591661277022482483839 : Int) * 3806052716036522643502801 * 10038823833133550672217003397642801031624534128001493 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH3) = N3.frac (89409330943194311656871077476233018810248725876063607591661277022482483839) (38208292715910125710760110427626784909425436599051026656205150216399277681893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38208292715910125710760110427626784909425436599051026656205150216399277681893 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (191041463579550628553800552138133924547127182995255133281025751081996388409465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38208292715910125710760110427626784909425436599051026656205150216399277681893 + (89409330943194311656871077476233018810248725876063607591661277022482483839 : Int) * 5) * (191041463579550628553800552138133924547127182995255133281025751081996388409465 : Int) = (38655339370626097269044465815007950003476680228431344694163456601511690101088 : Int) * 5 * 38208292715910125710760110427626784909425436599051026656205150216399277681893 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH3)) = N3.frac (38655339370626097269044465815007950003476680228431344694163456601511690101088) (191041463579550628553800552138133924547127182995255133281025751081996388409465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191041463579550628553800552138133924547127182995255133281025751081996388409465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (191041463579550628553800552138133924547127182995255133281025751081996388409465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38655339370626097269044465815007950003476680228431344694163456601511690101088 : Int) * 191041463579550628553800552138133924547127182995255133281025751081996388409465 = (38655339370626097269044465815007950003476680228431344694163456601511690101088 : Int) * 191041463579550628553800552138133924547127182995255133281025751081996388409465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH3)) = q11EdgeS005G029082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P07LogY ^ 2) 2 3 q11EdgeS005G029082P07LogH3 q11EdgeS005G029082P07LogH2 q11EdgeS005G029082P07LogH3_exact hBridge32
theorem q11EdgeS005G029082P07LogH1_exact : hsum (q11EdgeS005G029082P07LogY ^ 2) 1 5 = q11EdgeS005G029082P07LogH1 := by
  have hBridge1 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge8 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P07LogH1 = N3.frac (244750909522751280291218835797020424679427825178039985334109562587485190098075074574324212155187828643) (727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465) := by simp only [q11EdgeS005G029082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P07LogH2 = N3.frac (38655339370626097269044465815007950003476680228431344694163456601511690101088) (191041463579550628553800552138133924547127182995255133281025751081996388409465) := by simp only [q11EdgeS005G029082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (191041463579550628553800552138133924547127182995255133281025751081996388409465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61559820298611462190801 : Int) * (38655339370626097269044465815007950003476680228431344694163456601511690101088 : Int) * (727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 : Int) = (2379615745237583246129165055686447965842522423190200896262389308981893012260797958361847453633691488 : Int) * 3806052716036522643502801 * 191041463579550628553800552138133924547127182995255133281025751081996388409465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH2) = N3.frac (2379615745237583246129165055686447965842522423190200896262389308981893012260797958361847453633691488) (727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 + (2379615745237583246129165055686447965842522423190200896262389308981893012260797958361847453633691488 : Int) * 3) * (727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 : Int) = (244750909522751280291218835797020424679427825178039985334109562587485190098075074574324212155187828643 : Int) * 3 * 727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH2)) = N3.frac (244750909522751280291218835797020424679427825178039985334109562587485190098075074574324212155187828643) (727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (244750909522751280291218835797020424679427825178039985334109562587485190098075074574324212155187828643 : Int) * 727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 = (244750909522751280291218835797020424679427825178039985334109562587485190098075074574324212155187828643 : Int) * 727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH2)) = q11EdgeS005G029082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P07LogY ^ 2) 1 4 q11EdgeS005G029082P07LogH2 q11EdgeS005G029082P07LogH1 q11EdgeS005G029082P07LogH2_exact hBridge32
theorem q11EdgeS005G029082P07LogH0_exact : hsum (q11EdgeS005G029082P07LogY ^ 2) 0 6 = q11EdgeS005G029082P07LogH0 := by
  have hBridge1 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge8 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P07LogH0 = N3.frac (2782500584921718121855454676038303877837510724051660802658562261487021863004552852060526014062191574107080624291487366100926508) (2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465) := by simp only [q11EdgeS005G029082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P07LogH1 = N3.frac (244750909522751280291218835797020424679427825178039985334109562587485190098075074574324212155187828643) (727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465) := by simp only [q11EdgeS005G029082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61559820298611462190801 : Int) * (244750909522751280291218835797020424679427825178039985334109562587485190098075074574324212155187828643 : Int) * (2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 : Int) = (15066822008142281684614179470257243229720183967243727699124863320036544749266178107070858282215977754968366659113698958913043 : Int) * 3806052716036522643502801 * 727113881332541091135269012224001930140755908264549353313541519835509891257442829847887094104662411465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH1) = N3.frac (15066822008142281684614179470257243229720183967243727699124863320036544749266178107070858282215977754968366659113698958913043) (2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 + (15066822008142281684614179470257243229720183967243727699124863320036544749266178107070858282215977754968366659113698958913043 : Int) * 1) * (2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 : Int) = (2782500584921718121855454676038303877837510724051660802658562261487021863004552852060526014062191574107080624291487366100926508 : Int) * 1 * 2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH1)) = N3.frac (2782500584921718121855454676038303877837510724051660802658562261487021863004552852060526014062191574107080624291487366100926508) (2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2782500584921718121855454676038303877837510724051660802658562261487021863004552852060526014062191574107080624291487366100926508 : Int) * 2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 = (2782500584921718121855454676038303877837510724051660802658562261487021863004552852060526014062191574107080624291487366100926508 : Int) * 2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P07LogY ^ 2) * q11EdgeS005G029082P07LogH1)) = q11EdgeS005G029082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P07LogY ^ 2) 0 5 q11EdgeS005G029082P07LogH1 q11EdgeS005G029082P07LogH0 q11EdgeS005G029082P07LogH1_exact hBridge32
theorem q11EdgeS005G029082P07LogP0_exact : (q11EdgeS005G029082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P07LogP0 := by
  have hBridge1 : q11EdgeS005G029082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082P07LogP1_exact : (q11EdgeS005G029082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P07LogP1 := by
  have hBridge1 : q11EdgeS005G029082P07LogP1 = N3.frac (61559820298611462190801) (3806052716036522643502801) := by simp only [q11EdgeS005G029082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge10 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (61559820298611462190801 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1 * 3806052716036522643502801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P07LogP0 * (q11EdgeS005G029082P07LogY ^ 2)) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61559820298611462190801 : Int) * 3806052716036522643502801 = (61559820298611462190801 : Int) * 3806052716036522643502801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P07LogP0 * (q11EdgeS005G029082P07LogY ^ 2)) = q11EdgeS005G029082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P07LogY ^ 2) 0 q11EdgeS005G029082P07LogP0 q11EdgeS005G029082P07LogP1 q11EdgeS005G029082P07LogP0_exact hBridge19
theorem q11EdgeS005G029082P07LogP2_exact : (q11EdgeS005G029082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P07LogP2 := by
  have hBridge1 : q11EdgeS005G029082P07LogP2 = N3.frac (3789611475197335813973835783368175158529021601) (14486037277248990869000004902803464692098894845601) := by simp only [q11EdgeS005G029082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P07LogP1 = N3.frac (61559820298611462190801) (3806052716036522643502801) := by simp only [q11EdgeS005G029082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge10 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge9.trans hBridge8
  have hInt11 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14486037277248990869000004902803464692098894845601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61559820298611462190801 : Int) * (61559820298611462190801 : Int) * (14486037277248990869000004902803464692098894845601 : Int) = (3789611475197335813973835783368175158529021601 : Int) * 3806052716036522643502801 * 3806052716036522643502801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P07LogP1 * (q11EdgeS005G029082P07LogY ^ 2)) = N3.frac (3789611475197335813973835783368175158529021601) (14486037277248990869000004902803464692098894845601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14486037277248990869000004902803464692098894845601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14486037277248990869000004902803464692098894845601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3789611475197335813973835783368175158529021601 : Int) * 14486037277248990869000004902803464692098894845601 = (3789611475197335813973835783368175158529021601 : Int) * 14486037277248990869000004902803464692098894845601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P07LogP1 * (q11EdgeS005G029082P07LogY ^ 2)) = q11EdgeS005G029082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P07LogY ^ 2) 1 q11EdgeS005G029082P07LogP1 q11EdgeS005G029082P07LogP2 q11EdgeS005G029082P07LogP1_exact hBridge19
theorem q11EdgeS005G029082P07LogP3_exact : (q11EdgeS005G029082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P07LogP3 := by
  have hBridge1 : q11EdgeS005G029082P07LogP3 = N3.frac (233287801414703880931497660528517860149025944196535918126686512492401) (55134621523679835080461919808985259609560514572945204410108441870706028401) := by simp only [q11EdgeS005G029082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P07LogP2 = N3.frac (3789611475197335813973835783368175158529021601) (14486037277248990869000004902803464692098894845601) := by simp only [q11EdgeS005G029082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge10 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge9.trans hBridge8
  have hInt11 : (14486037277248990869000004902803464692098894845601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (55134621523679835080461919808985259609560514572945204410108441870706028401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3789611475197335813973835783368175158529021601 : Int) * (61559820298611462190801 : Int) * (55134621523679835080461919808985259609560514572945204410108441870706028401 : Int) = (233287801414703880931497660528517860149025944196535918126686512492401 : Int) * 14486037277248990869000004902803464692098894845601 * 3806052716036522643502801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P07LogP2 * (q11EdgeS005G029082P07LogY ^ 2)) = N3.frac (233287801414703880931497660528517860149025944196535918126686512492401) (55134621523679835080461919808985259609560514572945204410108441870706028401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55134621523679835080461919808985259609560514572945204410108441870706028401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (55134621523679835080461919808985259609560514572945204410108441870706028401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (233287801414703880931497660528517860149025944196535918126686512492401 : Int) * 55134621523679835080461919808985259609560514572945204410108441870706028401 = (233287801414703880931497660528517860149025944196535918126686512492401 : Int) * 55134621523679835080461919808985259609560514572945204410108441870706028401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P07LogP2 * (q11EdgeS005G029082P07LogY ^ 2)) = q11EdgeS005G029082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P07LogY ^ 2) 2 q11EdgeS005G029082P07LogP2 q11EdgeS005G029082P07LogP3 q11EdgeS005G029082P07LogP2_exact hBridge19
theorem q11EdgeS005G029082P07LogP4_exact : (q11EdgeS005G029082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P07LogP4 := by
  have hBridge1 : q11EdgeS005G029082P07LogP4 = N3.frac (14361155132947327755166368292312017783170306338782707050165863931425367353347039770324603201) (209845275997847356748995385923232880271502426627575570941859024483552638169536170230270445629051201) := by simp only [q11EdgeS005G029082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P07LogP3 = N3.frac (233287801414703880931497660528517860149025944196535918126686512492401) (55134621523679835080461919808985259609560514572945204410108441870706028401) := by simp only [q11EdgeS005G029082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge10 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge9.trans hBridge8
  have hInt11 : (55134621523679835080461919808985259609560514572945204410108441870706028401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (209845275997847356748995385923232880271502426627575570941859024483552638169536170230270445629051201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (233287801414703880931497660528517860149025944196535918126686512492401 : Int) * (61559820298611462190801 : Int) * (209845275997847356748995385923232880271502426627575570941859024483552638169536170230270445629051201 : Int) = (14361155132947327755166368292312017783170306338782707050165863931425367353347039770324603201 : Int) * 55134621523679835080461919808985259609560514572945204410108441870706028401 * 3806052716036522643502801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P07LogP3 * (q11EdgeS005G029082P07LogY ^ 2)) = N3.frac (14361155132947327755166368292312017783170306338782707050165863931425367353347039770324603201) (209845275997847356748995385923232880271502426627575570941859024483552638169536170230270445629051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (209845275997847356748995385923232880271502426627575570941859024483552638169536170230270445629051201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (209845275997847356748995385923232880271502426627575570941859024483552638169536170230270445629051201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14361155132947327755166368292312017783170306338782707050165863931425367353347039770324603201 : Int) * 209845275997847356748995385923232880271502426627575570941859024483552638169536170230270445629051201 = (14361155132947327755166368292312017783170306338782707050165863931425367353347039770324603201 : Int) * 209845275997847356748995385923232880271502426627575570941859024483552638169536170230270445629051201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P07LogP3 * (q11EdgeS005G029082P07LogY ^ 2)) = q11EdgeS005G029082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P07LogY ^ 2) 3 q11EdgeS005G029082P07LogP3 q11EdgeS005G029082P07LogP4 q11EdgeS005G029082P07LogP3_exact hBridge19
theorem q11EdgeS005G029082P07LogP5_exact : (q11EdgeS005G029082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P07LogP5 := by
  have hBridge1 : q11EdgeS005G029082P07LogP5 = N3.frac (884070129264719099087374372613325570579996314504231940979390626076853216640613859043945570199726331638194477354001) (798682182659040646513951081260619519367327717196079963913257546368538331386807120910088068046169003276222873775576815914001) := by simp only [q11EdgeS005G029082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P07LogP4 = N3.frac (14361155132947327755166368292312017783170306338782707050165863931425367353347039770324603201) (209845275997847356748995385923232880271502426627575570941859024483552638169536170230270445629051201) := by simp only [q11EdgeS005G029082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge10 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge9.trans hBridge8
  have hInt11 : (209845275997847356748995385923232880271502426627575570941859024483552638169536170230270445629051201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (798682182659040646513951081260619519367327717196079963913257546368538331386807120910088068046169003276222873775576815914001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14361155132947327755166368292312017783170306338782707050165863931425367353347039770324603201 : Int) * (61559820298611462190801 : Int) * (798682182659040646513951081260619519367327717196079963913257546368538331386807120910088068046169003276222873775576815914001 : Int) = (884070129264719099087374372613325570579996314504231940979390626076853216640613859043945570199726331638194477354001 : Int) * 209845275997847356748995385923232880271502426627575570941859024483552638169536170230270445629051201 * 3806052716036522643502801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P07LogP4 * (q11EdgeS005G029082P07LogY ^ 2)) = N3.frac (884070129264719099087374372613325570579996314504231940979390626076853216640613859043945570199726331638194477354001) (798682182659040646513951081260619519367327717196079963913257546368538331386807120910088068046169003276222873775576815914001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (798682182659040646513951081260619519367327717196079963913257546368538331386807120910088068046169003276222873775576815914001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (798682182659040646513951081260619519367327717196079963913257546368538331386807120910088068046169003276222873775576815914001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (884070129264719099087374372613325570579996314504231940979390626076853216640613859043945570199726331638194477354001 : Int) * 798682182659040646513951081260619519367327717196079963913257546368538331386807120910088068046169003276222873775576815914001 = (884070129264719099087374372613325570579996314504231940979390626076853216640613859043945570199726331638194477354001 : Int) * 798682182659040646513951081260619519367327717196079963913257546368538331386807120910088068046169003276222873775576815914001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P07LogP4 * (q11EdgeS005G029082P07LogY ^ 2)) = q11EdgeS005G029082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P07LogY ^ 2) 4 q11EdgeS005G029082P07LogP4 q11EdgeS005G029082P07LogP5 q11EdgeS005G029082P07LogP4_exact hBridge19
theorem q11EdgeS005G029082P07LogP6_exact : (q11EdgeS005G029082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P07LogP6 := by
  have hBridge1 : q11EdgeS005G029082P07LogP6 = N3.frac (54423198288906314069329150582330647698669895703415927145896292537653895475530368078796765006112790910115327780962469565723274633082744801) (3039826490559419739248114577101384151498838973969825302241805005818834243393489168588684576132789337123004095680864454099743119800653575843018616801) := by simp only [q11EdgeS005G029082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P07LogP5 = N3.frac (884070129264719099087374372613325570579996314504231940979390626076853216640613859043945570199726331638194477354001) (798682182659040646513951081260619519367327717196079963913257546368538331386807120910088068046169003276222873775576815914001) := by simp only [q11EdgeS005G029082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge10 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge9.trans hBridge8
  have hInt11 : (798682182659040646513951081260619519367327717196079963913257546368538331386807120910088068046169003276222873775576815914001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3039826490559419739248114577101384151498838973969825302241805005818834243393489168588684576132789337123004095680864454099743119800653575843018616801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (884070129264719099087374372613325570579996314504231940979390626076853216640613859043945570199726331638194477354001 : Int) * (61559820298611462190801 : Int) * (3039826490559419739248114577101384151498838973969825302241805005818834243393489168588684576132789337123004095680864454099743119800653575843018616801 : Int) = (54423198288906314069329150582330647698669895703415927145896292537653895475530368078796765006112790910115327780962469565723274633082744801 : Int) * 798682182659040646513951081260619519367327717196079963913257546368538331386807120910088068046169003276222873775576815914001 * 3806052716036522643502801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P07LogP5 * (q11EdgeS005G029082P07LogY ^ 2)) = N3.frac (54423198288906314069329150582330647698669895703415927145896292537653895475530368078796765006112790910115327780962469565723274633082744801) (3039826490559419739248114577101384151498838973969825302241805005818834243393489168588684576132789337123004095680864454099743119800653575843018616801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3039826490559419739248114577101384151498838973969825302241805005818834243393489168588684576132789337123004095680864454099743119800653575843018616801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3039826490559419739248114577101384151498838973969825302241805005818834243393489168588684576132789337123004095680864454099743119800653575843018616801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (54423198288906314069329150582330647698669895703415927145896292537653895475530368078796765006112790910115327780962469565723274633082744801 : Int) * 3039826490559419739248114577101384151498838973969825302241805005818834243393489168588684576132789337123004095680864454099743119800653575843018616801 = (54423198288906314069329150582330647698669895703415927145896292537653895475530368078796765006112790910115327780962469565723274633082744801 : Int) * 3039826490559419739248114577101384151498838973969825302241805005818834243393489168588684576132789337123004095680864454099743119800653575843018616801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P07LogP5 * (q11EdgeS005G029082P07LogY ^ 2)) = q11EdgeS005G029082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P07LogY ^ 2) 5 q11EdgeS005G029082P07LogP5 q11EdgeS005G029082P07LogP6 q11EdgeS005G029082P07LogP5_exact hBridge19
def q11EdgeS005G029082P07LogPositive : QI := ⟨((240466934605 : Rat) / 549755813888), ((480933869223 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P07LogPositive_exact : logPos q11EdgeS005G029082P07LogArgument q11EdgeS005G029082P07LogK = q11EdgeS005G029082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082P07LogArgument q11EdgeS005G029082P07LogK q11EdgeS005G029082P07LogDown q11EdgeS005G029082P07LogUp q11EdgeS005G029082P07LogY q11EdgeS005G029082P07LogH0 q11EdgeS005G029082P07LogP6 q11EdgeS005G029082P07LogPositive
    q11EdgeS005G029082P07LogDown_exact q11EdgeS005G029082P07LogUp_exact q11EdgeS005G029082P07LogY_exact q11EdgeS005G029082P07LogH0_exact q11EdgeS005G029082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P07LogDown = N3.frac (851399112375) (1099511627776) := by simp only [q11EdgeS005G029082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P07LogUp = N3.frac (106424889047) (137438953472) := by simp only [q11EdgeS005G029082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P07LogY = N3.frac (-248112515401) (1950910740151) := by simp only [q11EdgeS005G029082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082P07LogH0 = N3.frac (2782500584921718121855454676038303877837510724051660802658562261487021863004552852060526014062191574107080624291487366100926508) (2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465) := by simp only [q11EdgeS005G029082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P07LogP6 = N3.frac (54423198288906314069329150582330647698669895703415927145896292537653895475530368078796765006112790910115327780962469565723274633082744801) (3039826490559419739248114577101384151498838973969825302241805005818834243393489168588684576132789337123004095680864454099743119800653575843018616801) := by simp only [q11EdgeS005G029082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (851399112375 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1950910740151 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-248112515401 : Int) * 1 < (0 : Int) * 1950910740151 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G029082P07LogY) = N3.frac (248112515401) (1950910740151) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-248112515401) (1950910740151))
  have hInt18 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-248112515401 : Int) * (2782500584921718121855454676038303877837510724051660802658562261487021863004552852060526014062191574107080624291487366100926508 : Int) * (5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215 : Int) = (-690373219229681295888242293004411136555877402096770352019250550847716101146340831639985735248166649502455474217670353834913053536519149708 : Int) * 1950910740151 * 2767433762913575840170840496568046634607790540084417074959437398166985318255286673953455155779975596352112257632373667142013465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogH0) = N3.frac (-690373219229681295888242293004411136555877402096770352019250550847716101146340831639985735248166649502455474217670353834913053536519149708) (5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-690373219229681295888242293004411136555877402096770352019250550847716101146340831639985735248166649502455474217670353834913053536519149708 : Int) * (5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215 : Int) = (-1380746438459362591776484586008822273111754804193540704038501101695432202292681663279971470496333299004910948435340707669826107073038299416 : Int) * 1 * 5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogH0)) = N3.frac (-1380746438459362591776484586008822273111754804193540704038501101695432202292681663279971470496333299004910948435340707669826107073038299416) (5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3039826490559419739248114577101384151498838973969825302241805005818834243393489168588684576132789337123004095680864454099743119800653575843018616801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5930430148627894377541618633844113711167181058724637303136727083476238775594776035825752246506697754946800581233359694435236416229262931221448263489311153876951 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (248112515401 : Int) * (54423198288906314069329150582330647698669895703415927145896292537653895475530368078796765006112790910115327780962469565723274633082744801 : Int) * (5930430148627894377541618633844113711167181058724637303136727083476238775594776035825752246506697754946800581233359694435236416229262931221448263489311153876951 : Int) = (13503076623627944696972571855596760945610539704928847952294887856197453513580172668593661139128137693829082070740213884728509759104895143545465180201 : Int) * 1950910740151 * 3039826490559419739248114577101384151498838973969825302241805005818834243393489168588684576132789337123004095680864454099743119800653575843018616801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G029082P07LogY) * q11EdgeS005G029082P07LogP6) = N3.frac (13503076623627944696972571855596760945610539704928847952294887856197453513580172668593661139128137693829082070740213884728509759104895143545465180201) (5930430148627894377541618633844113711167181058724637303136727083476238775594776035825752246506697754946800581233359694435236416229262931221448263489311153876951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1950910740151 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-248112515401 : Int) * (-248112515401 : Int) * (3806052716036522643502801 : Int) = (61559820298611462190801 : Int) * 1950910740151 * 1950910740151 := by decide +kernel
  have hBridge37 : (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) = N3.frac (61559820298611462190801) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G029082P07LogY ^ 2) = (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogY) := pow_two q11EdgeS005G029082P07LogY
  have hBridge39 : (q11EdgeS005G029082P07LogY ^ 2) = N3.frac (61559820298611462190801) (3806052716036522643502801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3806052716036522643502801 - (61559820298611462190801 : Int) * 1) * (3806052716036522643502801 : Int) = (3744492895737911181312000 : Int) * 1 * 3806052716036522643502801 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G029082P07LogY ^ 2)) = N3.frac (3744492895737911181312000) (3806052716036522643502801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5930430148627894377541618633844113711167181058724637303136727083476238775594776035825752246506697754946800581233359694435236416229262931221448263489311153876951 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3806052716036522643502801 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5834510243812919241376353028930508927764736676117457118115239961438817555080603247191013365604941100787011430081179304792983314384251171653475820807873626112000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3744492895737911181312000 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (13503076623627944696972571855596760945610539704928847952294887856197453513580172668593661139128137693829082070740213884728509759104895143545465180201 : Int) * 3806052716036522643502801 * (5834510243812919241376353028930508927764736676117457118115239961438817555080603247191013365604941100787011430081179304792983314384251171653475820807873626112000 : Int) = (13503076623627944696972571855596760945610539704928847952294887856197453513580172668593661139128137693829082070740213884728509759104895143545465180201 : Int) * 5930430148627894377541618633844113711167181058724637303136727083476238775594776035825752246506697754946800581233359694435236416229262931221448263489311153876951 * (3744492895737911181312000 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G029082P07LogY) * q11EdgeS005G029082P07LogP6) / ((1 : Rat) - (q11EdgeS005G029082P07LogY ^ 2))) = N3.frac (13503076623627944696972571855596760945610539704928847952294887856197453513580172668593661139128137693829082070740213884728509759104895143545465180201) (5834510243812919241376353028930508927764736676117457118115239961438817555080603247191013365604941100787011430081179304792983314384251171653475820807873626112000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5834510243812919241376353028930508927764736676117457118115239961438817555080603247191013365604941100787011430081179304792983314384251171653475820807873626112000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2917255121906459620688176514465254463882368338058728559057619980719408777540301623595506682802470550393505715040589652396491657192125585826737910403936813056000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (13503076623627944696972571855596760945610539704928847952294887856197453513580172668593661139128137693829082070740213884728509759104895143545465180201 : Int) * (2917255121906459620688176514465254463882368338058728559057619980719408777540301623595506682802470550393505715040589652396491657192125585826737910403936813056000 : Int) = (13503076623627944696972571855596760945610539704928847952294887856197453513580172668593661139128137693829082070740213884728509759104895143545465180201 : Int) * 1 * 5834510243812919241376353028930508927764736676117457118115239961438817555080603247191013365604941100787011430081179304792983314384251171653475820807873626112000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G029082P07LogY) * q11EdgeS005G029082P07LogP6) / ((1 : Rat) - (q11EdgeS005G029082P07LogY ^ 2)))) = N3.frac (13503076623627944696972571855596760945610539704928847952294887856197453513580172668593661139128137693829082070740213884728509759104895143545465180201) (2917255121906459620688176514465254463882368338058728559057619980719408777540301623595506682802470550393505715040589652396491657192125585826737910403936813056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G029082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G029082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G029082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G029082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((106424889047 : Int) * 1099511627776 - (851399112375 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G029082P07LogUp - q11EdgeS005G029082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (851399112375 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (851399112375 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (851399112375 : Int) = (1 : Int) * 1099511627776 * (851399112375 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P07LogUp - q11EdgeS005G029082P07LogDown) / q11EdgeS005G029082P07LogDown) = N3.frac (1) (851399112375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2917255121906459620688176514465254463882368338058728559057619980719408777540301623595506682802470550393505715040589652396491657192125585826737910403936813056000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (32089806340971055827569941659117799102706051718646014149633819787913496552943317859550573510827176054328562865446486176361408229113381444094117014443304943616000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1380746438459362591776484586008822273111754804193540704038501101695432202292681663279971470496333299004910948435340707669826107073038299416 : Int) * 2917255121906459620688176514465254463882368338058728559057619980719408777540301623595506682802470550393505715040589652396491657192125585826737910403936813056000 - (13503076623627944696972571855596760945610539704928847952294887856197453513580172668593661139128137693829082070740213884728509759104895143545465180201 : Int) * 5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215) * (32089806340971055827569941659117799102706051718646014149633819787913496552943317859550573510827176054328562865446486176361408229113381444094117014443304943616000 : Int) = (-8206659094793781789894378692922855697568778205466130941391061857864489564070614879247531181893430148815182016468692281862619247123036781562818195002936814940611 : Int) * 5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215 * 2917255121906459620688176514465254463882368338058728559057619980719408777540301623595506682802470550393505715040589652396491657192125585826737910403936813056000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P07LogY) * q11EdgeS005G029082P07LogP6) / ((1 : Rat) - (q11EdgeS005G029082P07LogY ^ 2))))) = N3.frac (-8206659094793781789894378692922855697568778205466130941391061857864489564070614879247531181893430148815182016468692281862619247123036781562818195002936814940611) (32089806340971055827569941659117799102706051718646014149633819787913496552943317859550573510827176054328562865446486176361408229113381444094117014443304943616000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G029082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (32089806340971055827569941659117799102706051718646014149633819787913496552943317859550573510827176054328562865446486176361408229113381444094117014443304943616000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (122412896503338073072700277935477444086860854029258782003913191939977632724545737684442800563152984826387645208154625611730225483373189712883441980145664000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8206659094793781789894378692922855697568778205466130941391061857864489564070614879247531181893430148815182016468692281862619247123036781562818195002936814940611 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 32089806340971055827569941659117799102706051718646014149633819787913496552943317859550573510827176054328562865446486176361408229113381444094117014443304943616000) * (122412896503338073072700277935477444086860854029258782003913191939977632724545737684442800563152984826387645208154625611730225483373189712883441980145664000000000000000000000 : Int) = (53544234066638796079005962678791046218116021232850236039212667015329048209886958080718208143034951910728894128881833603151864500403592791534763597247642194857555570744121013 : Int) * 32089806340971055827569941659117799102706051718646014149633819787913496552943317859550573510827176054328562865446486176361408229113381444094117014443304943616000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P07LogY) * q11EdgeS005G029082P07LogP6) / ((1 : Rat) - (q11EdgeS005G029082P07LogY ^ 2))))) + ((q11EdgeS005G029082P07LogK : Rat) * L2.lo)) = N3.frac (53544234066638796079005962678791046218116021232850236039212667015329048209886958080718208143034951910728894128881833603151864500403592791534763597247642194857555570744121013) (122412896503338073072700277935477444086860854029258782003913191939977632724545737684442800563152984826387645208154625611730225483373189712883441980145664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2917255121906459620688176514465254463882368338058728559057619980719408777540301623595506682802470550393505715040589652396491657192125585826737910403936813056000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (10696602113657018609189980553039266367568683906215338049877939929304498850981105953183524503609058684776187621815495392120469409704460481364705671481101647872000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1380746438459362591776484586008822273111754804193540704038501101695432202292681663279971470496333299004910948435340707669826107073038299416 : Int) * 2917255121906459620688176514465254463882368338058728559057619980719408777540301623595506682802470550393505715040589652396491657192125585826737910403936813056000 + (13503076623627944696972571855596760945610539704928847952294887856197453513580172668593661139128137693829082070740213884728509759104895143545465180201 : Int) * 5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215) * (10696602113657018609189980553039266367568683906215338049877939929304498850981105953183524503609058684776187621815495392120469409704460481364705671481101647872000 : Int) = (-2735553031498904701391521303196486372248549821554233022627542400971334010411423633982922461061456534584787662401484158768778180553003188954170167281645526992063 : Int) * 5399016250724591296593766111447332235258969294146866149730498462760503017929771617051222211286499196384016940149813709823027597831558133215 * 2917255121906459620688176514465254463882368338058728559057619980719408777540301623595506682802470550393505715040589652396491657192125585826737910403936813056000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P07LogY) * q11EdgeS005G029082P07LogP6) / ((1 : Rat) - (q11EdgeS005G029082P07LogY ^ 2))))) = N3.frac (-2735553031498904701391521303196486372248549821554233022627542400971334010411423633982922461061456534584787662401484158768778180553003188954170167281645526992063) (10696602113657018609189980553039266367568683906215338049877939929304498850981105953183524503609058684776187621815495392120469409704460481364705671481101647872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10696602113657018609189980553039266367568683906215338049877939929304498850981105953183524503609058684776187621815495392120469409704460481364705671481101647872000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (851399112375 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (32089806340971055827569941659117799102706051718646014149633819787913496552943317859550573510827176054328562865446486176361408229113381444094117014443304943616000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2735553031498904701391521303196486372248549821554233022627542400971334010411423633982922461061456534584787662401484158768778180553003188954170167281645526992063 : Int) * 851399112375 + (1 : Int) * 10696602113657018609189980553039266367568683906215338049877939929304498850981105953183524503609058684776187621815495392120469409704460481364705671481101647872000) * (32089806340971055827569941659117799102706051718646014149633819787913496552943317859550573510827176054328562865446486176361408229113381444094117014443304943616000 : Int) = (-8206659094459023430230289167265712233054146721213287855758745154980672671815212702636484692998236822480065178121857515296469903935894148481682898220088349216317 : Int) * 10696602113657018609189980553039266367568683906215338049877939929304498850981105953183524503609058684776187621815495392120469409704460481364705671481101647872000 * 851399112375 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P07LogY) * q11EdgeS005G029082P07LogP6) / ((1 : Rat) - (q11EdgeS005G029082P07LogY ^ 2))))) + ((q11EdgeS005G029082P07LogUp - q11EdgeS005G029082P07LogDown) / q11EdgeS005G029082P07LogDown)) = N3.frac (-8206659094459023430230289167265712233054146721213287855758745154980672671815212702636484692998236822480065178121857515296469903935894148481682898220088349216317) (32089806340971055827569941659117799102706051718646014149633819787913496552943317859550573510827176054328562865446486176361408229113381444094117014443304943616000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G029082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (32089806340971055827569941659117799102706051718646014149633819787913496552943317859550573510827176054328562865446486176361408229113381444094117014443304943616000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (122412896503338073072700277935477444086860854029258782003913191939977632724545737684442800563152984826387645208154625611730225483373189712883441980145664000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8206659094459023430230289167265712233054146721213287855758745154980672671815212702636484692998236822480065178121857515296469903935894148481682898220088349216317 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 32089806340971055827569941659117799102706051718646014149633819787913496552943317859550573510827176054328562865446486176361408229113381444094117014443304943616000) * (122412896503338073072700277935477444086860854029258782003913191939977632724545737684442800563152984826387645208154625611730225483373189712883441980145664000000000000000000000 : Int) = (53544234067915797878384088182323892746521025451569569248193314119983218842840739194911018146117748557589655435101552317371827215753130142217963308139220286167629869657860427 : Int) * 32089806340971055827569941659117799102706051718646014149633819787913496552943317859550573510827176054328562865446486176361408229113381444094117014443304943616000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P07LogY) * q11EdgeS005G029082P07LogP6) / ((1 : Rat) - (q11EdgeS005G029082P07LogY ^ 2))))) + ((q11EdgeS005G029082P07LogUp - q11EdgeS005G029082P07LogDown) / q11EdgeS005G029082P07LogDown)) + ((q11EdgeS005G029082P07LogK : Rat) * L2.hi)) = N3.frac (53544234067915797878384088182323892746521025451569569248193314119983218842840739194911018146117748557589655435101552317371827215753130142217963308139220286167629869657860427) (122412896503338073072700277935477444086860854029258782003913191939977632724545737684442800563152984826387645208154625611730225483373189712883441980145664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (122412896503338073072700277935477444086860854029258782003913191939977632724545737684442800563152984826387645208154625611730225483373189712883441980145664000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (480933869210 : Int) * 122412896503338073072700277935477444086860854029258782003913191939977632724545737684442800563152984826387645208154625611730225483373189712883441980145664000000000000000000000 ≤ (53544234066638796079005962678791046218116021232850236039212667015329048209886958080718208143034951910728894128881833603151864500403592791534763597247642194857555570744121013 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (53544234066638796079005962678791046218116021232850236039212667015329048209886958080718208143034951910728894128881833603151864500403592791534763597247642194857555570744121013 : Int) * 1099511627776 < ((480933869210 : Int)+1) * 122412896503338073072700277935477444086860854029258782003913191939977632724545737684442800563152984826387645208154625611730225483373189712883441980145664000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P07LogY) * q11EdgeS005G029082P07LogP6) / ((1 : Rat) - (q11EdgeS005G029082P07LogY ^ 2))))) + ((q11EdgeS005G029082P07LogK : Rat) * L2.lo))) = N3.frac (480933869210) 1099511627776 := root129_rdn_cert (480933869210 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (122412896503338073072700277935477444086860854029258782003913191939977632724545737684442800563152984826387645208154625611730225483373189712883441980145664000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((480933869223 : Int)-1) * 122412896503338073072700277935477444086860854029258782003913191939977632724545737684442800563152984826387645208154625611730225483373189712883441980145664000000000000000000000 < (53544234067915797878384088182323892746521025451569569248193314119983218842840739194911018146117748557589655435101552317371827215753130142217963308139220286167629869657860427 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (53544234067915797878384088182323892746521025451569569248193314119983218842840739194911018146117748557589655435101552317371827215753130142217963308139220286167629869657860427 : Int) * 1099511627776 ≤ (480933869223 : Int) * 122412896503338073072700277935477444086860854029258782003913191939977632724545737684442800563152984826387645208154625611730225483373189712883441980145664000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P07LogY) * q11EdgeS005G029082P07LogP6) / ((1 : Rat) - (q11EdgeS005G029082P07LogY ^ 2))))) + ((q11EdgeS005G029082P07LogUp - q11EdgeS005G029082P07LogDown) / q11EdgeS005G029082P07LogDown)) + ((q11EdgeS005G029082P07LogK : Rat) * L2.hi))) = N3.frac (480933869223) 1099511627776 := root129_rup_cert (480933869223 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G029082P07LogPositive.lo = N3.frac (240466934605) (549755813888) := by simp only [q11EdgeS005G029082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G029082P07LogPositive.hi = N3.frac (480933869223) (1099511627776) := by simp only [q11EdgeS005G029082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (480933869210 : Int) * 549755813888 = (240466934605 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P07LogY) * q11EdgeS005G029082P07LogP6) / ((1 : Rat) - (q11EdgeS005G029082P07LogY ^ 2))))) + ((q11EdgeS005G029082P07LogK : Rat) * L2.lo))) = q11EdgeS005G029082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (480933869223 : Int) * 1099511627776 = (480933869223 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G029082P07LogY * q11EdgeS005G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P07LogY) * q11EdgeS005G029082P07LogP6) / ((1 : Rat) - (q11EdgeS005G029082P07LogY ^ 2))))) + ((q11EdgeS005G029082P07LogUp - q11EdgeS005G029082P07LogDown) / q11EdgeS005G029082P07LogDown)) + ((q11EdgeS005G029082P07LogK : Rat) * L2.hi))) = q11EdgeS005G029082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G029082P07LogValue : QI := ⟨((240466934605 : Rat) / 549755813888), ((480933869223 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P07LogValue_exact : logI q11EdgeS005G029082P07LogArgument = q11EdgeS005G029082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082P07LogArgument q11EdgeS005G029082P07LogK q11EdgeS005G029082P07LogPositive q11EdgeS005G029082P07LogValue q11EdgeS005G029082P07LogK_exact q11EdgeS005G029082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P07LogArgument = N3.frac (89610339455450869855013715397971289) (57862175781056016816048624656640625) := by simp only [q11EdgeS005G029082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (57862175781056016816048624656640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 57862175781056016816048624656640625 < (89610339455450869855013715397971289 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P07LogPositive.lo = N3.frac (240466934605) (549755813888) := by simp only [q11EdgeS005G029082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082P07LogPositive.hi = N3.frac (480933869223) (1099511627776) := by simp only [q11EdgeS005G029082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082P07LogValue.lo = N3.frac (240466934605) (549755813888) := by simp only [q11EdgeS005G029082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082P07LogValue.hi = N3.frac (480933869223) (1099511627776) := by simp only [q11EdgeS005G029082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (240466934605 : Int) * 549755813888 = (240466934605 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P07LogPositive.lo = q11EdgeS005G029082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (480933869223 : Int) * 1099511627776 = (480933869223 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082P07LogPositive.hi = q11EdgeS005G029082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082P07AtanMagnitude : Rat := ((266796847883149733 : Rat) / 135756331031250000)
def q11EdgeS005G029082P07AtanReduced : Rat := ((135756331031250000 : Rat) / 266796847883149733)
def q11EdgeS005G029082P07AtanRatio : Rat := ((4715814179350267 : Rat) / 669350026797549466)
def q11EdgeS005G029082P07AtanDown : Rat := ((3873229489 : Rat) / 549755813888)
def q11EdgeS005G029082P07AtanUp : Rat := ((7746458979 : Rat) / 1099511627776)
def q11EdgeS005G029082P07AtanIndex : Nat := 2
theorem q11EdgeS005G029082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082P07AtanArgument = q11EdgeS005G029082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082P07AtanArgument = N3.frac (-266796847883149733) (135756331031250000) := by simp only [q11EdgeS005G029082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (135756331031250000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-266796847883149733 : Int) * 1 < (0 : Int) * 135756331031250000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G029082P07AtanArgument) = N3.frac (266796847883149733) (135756331031250000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-266796847883149733) (135756331031250000))
  have hBridge8 : q11EdgeS005G029082P07AtanMagnitude = N3.frac (266796847883149733) (135756331031250000) := by simp only [q11EdgeS005G029082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (135756331031250000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (135756331031250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (266796847883149733 : Int) * 135756331031250000 = (266796847883149733 : Int) * 135756331031250000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G029082P07AtanArgument) = q11EdgeS005G029082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G029082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082P07AtanMagnitude = q11EdgeS005G029082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G029082P07AtanMagnitude = N3.frac (266796847883149733) (135756331031250000) := by simp only [q11EdgeS005G029082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (135756331031250000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 135756331031250000 < (266796847883149733 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G029082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (135756331031250000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (266796847883149733 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (266796847883149733 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 135756331031250000 * (266796847883149733 : Int) = (135756331031250000 : Int) * 1 * (266796847883149733 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G029082P07AtanMagnitude) = N3.frac (135756331031250000) (266796847883149733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G029082P07AtanReduced = N3.frac (135756331031250000) (266796847883149733) := by simp only [q11EdgeS005G029082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (266796847883149733 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (266796847883149733 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (135756331031250000 : Int) * 266796847883149733 = (135756331031250000 : Int) * 266796847883149733 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G029082P07AtanMagnitude) = q11EdgeS005G029082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G029082P07AtanIndex_exact : atIdx q11EdgeS005G029082P07AtanReduced = q11EdgeS005G029082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G029082P07AtanReduced = N3.frac (135756331031250000) (266796847883149733) := by simp only [q11EdgeS005G029082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (266796847883149733 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 266796847883149733 ≤ (135756331031250000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (266796847883149733 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 266796847883149733 ≤ (135756331031250000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (266796847883149733 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (135756331031250000 : Int) * 8 < (5 : Int) * 266796847883149733 := by decide +kernel
  have hBridge37 : q11EdgeS005G029082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G029082P07AtanIndex]
theorem q11EdgeS005G029082P07AtanRatio_exact : (q11EdgeS005G029082P07AtanReduced - (q11EdgeS005G029082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082P07AtanReduced * ((q11EdgeS005G029082P07AtanIndex : Rat) / 4)) = q11EdgeS005G029082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G029082P07AtanReduced = N3.frac (135756331031250000) (266796847883149733) := by simp only [q11EdgeS005G029082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G029082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G029082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G029082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (266796847883149733 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (533593695766299466 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((135756331031250000 : Int) * 2 - (1 : Int) * 266796847883149733) * (533593695766299466 : Int) = (4715814179350267 : Int) * 266796847883149733 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082P07AtanReduced - ((q11EdgeS005G029082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (4715814179350267) (533593695766299466) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (266796847883149733 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (266796847883149733 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (135756331031250000 : Int) * (1 : Int) * (266796847883149733 : Int) = (67878165515625000 : Int) * 266796847883149733 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P07AtanReduced * ((q11EdgeS005G029082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (67878165515625000) (266796847883149733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (266796847883149733 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (266796847883149733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 266796847883149733 + (67878165515625000 : Int) * 1) * (266796847883149733 : Int) = (334675013398774733 : Int) * 1 * 266796847883149733 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082P07AtanReduced * ((q11EdgeS005G029082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (334675013398774733) (266796847883149733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (533593695766299466 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (266796847883149733 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (669350026797549466 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (334675013398774733 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4715814179350267 : Int) * 266796847883149733 * (669350026797549466 : Int) = (4715814179350267 : Int) * 533593695766299466 * (334675013398774733 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082P07AtanReduced - ((q11EdgeS005G029082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P07AtanReduced * ((q11EdgeS005G029082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4715814179350267) (669350026797549466) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082P07AtanRatio = N3.frac (4715814179350267) (669350026797549466) := by simp only [q11EdgeS005G029082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (669350026797549466 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (669350026797549466 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4715814179350267 : Int) * 669350026797549466 = (4715814179350267 : Int) * 669350026797549466 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082P07AtanReduced - ((q11EdgeS005G029082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P07AtanReduced * ((q11EdgeS005G029082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082P07AtanDown_exact : rdn q11EdgeS005G029082P07AtanRatio = q11EdgeS005G029082P07AtanDown := by
  have hBridge1 : q11EdgeS005G029082P07AtanRatio = N3.frac (4715814179350267) (669350026797549466) := by simp only [q11EdgeS005G029082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (669350026797549466 : Nat) := by decide +kernel
  have hInt3 : (7746458978 : Int) * 669350026797549466 ≤ (4715814179350267 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4715814179350267 : Int) * 1099511627776 < ((7746458978 : Int)+1) * 669350026797549466 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082P07AtanRatio) = N3.frac (7746458978) 1099511627776 := root129_rdn_cert (7746458978 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7746458978 : Int) * 549755813888 = (3873229489 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082P07AtanRatio) = q11EdgeS005G029082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082P07AtanUp_exact : rup q11EdgeS005G029082P07AtanRatio = q11EdgeS005G029082P07AtanUp := by
  have hBridge1 : q11EdgeS005G029082P07AtanRatio = N3.frac (4715814179350267) (669350026797549466) := by simp only [q11EdgeS005G029082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (669350026797549466 : Nat) := by decide +kernel
  have hInt3 : ((7746458979 : Int)-1) * 669350026797549466 < (4715814179350267 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4715814179350267 : Int) * 1099511627776 ≤ (7746458979 : Int) * 669350026797549466 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082P07AtanRatio) = N3.frac (7746458979) 1099511627776 := root129_rup_cert (7746458979 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P07AtanUp = N3.frac (7746458979) (1099511627776) := by simp only [q11EdgeS005G029082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7746458979 : Int) * 1099511627776 = (7746458979 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082P07AtanRatio) = q11EdgeS005G029082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082P07AtanH0 : Rat := ((8737644325452035012480014012996613638970869115065919763324257178859951265494402096290585567777551807986999702308679472677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G029082P07AtanH1 : Rat := ((9636685758805998161000902201526579823390333079437268934027864732756601221928832000468770299873723 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G029082P07AtanH2 : Rat := ((19130962585175581215405124623506945910591237725635082130561397258756246117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G029082P07AtanH3 : Rat := ((9042692273461363246905761176351749069261677129599 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G029082P07AtanH4 : Rat := ((3324410986780160097631895 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G029082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P07AtanP1 : Rat := ((15001906674459201121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G029082P07AtanP2 : Rat := ((225057203869183526999887228777527656641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G029082P07AtanP3 : Rat := ((3376287168860229496936322027598038995710422481572050294561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G029082P07AtanP4 : Rat := ((50650745013415236716019205656146658539750456841887323520759819137644791402881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G029082P07AtanP5 : Rat := ((759857749683085138112983800783601483765113558932716034324140686988488896507982038239808117829601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G029082P07AtanP6 : Rat := ((11399315046610223848822393537189319515026830227882808439228342017983876418524815249114418952754854391189326866182721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G029082P07AtanH6_exact : hsum (-q11EdgeS005G029082P07AtanDown ^ 2) 6 0 = q11EdgeS005G029082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge8 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (-15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082P07AtanH5_exact : hsum (-q11EdgeS005G029082P07AtanDown ^ 2) 5 1 = q11EdgeS005G029082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge8 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (-15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-15001906674459201121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH6)) = q11EdgeS005G029082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P07AtanDown ^ 2) 5 0 q11EdgeS005G029082P07AtanH6 q11EdgeS005G029082P07AtanH5 q11EdgeS005G029082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_748e96ad2292726c : q11EdgeS005G029082P07AtanH4 = N3.frac (3324410986780160097631895) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanH4_exact : hsum (-q11EdgeS005G029082P07AtanDown ^ 2) 4 2 = q11EdgeS005G029082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge8 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (-15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P07AtanH4 = N3.frac (3324410986780160097631895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_748e96ad2292726c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15001906674459201121 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-15001906674459201121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH5) = N3.frac (-15001906674459201121) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-15001906674459201121 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324410986780160097631895 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH5)) = N3.frac (3324410986780160097631895) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324410986780160097631895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324410986780160097631895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH5)) = q11EdgeS005G029082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P07AtanDown ^ 2) 4 1 q11EdgeS005G029082P07AtanH5 q11EdgeS005G029082P07AtanH4 q11EdgeS005G029082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3bcb02dd01a50863 : q11EdgeS005G029082P07AtanH3 = N3.frac (9042692273461363246905761176351749069261677129599) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanH3_exact : hsum (-q11EdgeS005G029082P07AtanDown ^ 2) 3 3 = q11EdgeS005G029082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge8 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (-15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P07AtanH3 = N3.frac (9042692273461363246905761176351749069261677129599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3bcb02dd01a50863
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P07AtanH4 = N3.frac (3324410986780160097631895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_748e96ad2292726c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15001906674459201121 : Int) * (3324410986780160097631895 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-49872503371222782791246582893159265629354295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH4) = N3.frac (-49872503371222782791246582893159265629354295) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-49872503371222782791246582893159265629354295 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042692273461363246905761176351749069261677129599 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH4)) = N3.frac (9042692273461363246905761176351749069261677129599) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042692273461363246905761176351749069261677129599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042692273461363246905761176351749069261677129599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH4)) = q11EdgeS005G029082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P07AtanDown ^ 2) 3 2 q11EdgeS005G029082P07AtanH4 q11EdgeS005G029082P07AtanH3 q11EdgeS005G029082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_96e49d4121d2ea0c : q11EdgeS005G029082P07AtanH2 = N3.frac (19130962585175581215405124623506945910591237725635082130561397258756246117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanH2_exact : hsum (-q11EdgeS005G029082P07AtanDown ^ 2) 2 4 = q11EdgeS005G029082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge8 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (-15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P07AtanH2 = N3.frac (19130962585175581215405124623506945910591237725635082130561397258756246117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_96e49d4121d2ea0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P07AtanH3 = N3.frac (9042692273461363246905761176351749069261677129599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3bcb02dd01a50863
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15001906674459201121 : Int) * (9042692273461363246905761176351749069261677129599 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-135657625572320672803725344993728720647269044245880069823977923080479 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH3) = N3.frac (-135657625572320672803725344993728720647269044245880069823977923080479) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-135657625572320672803725344993728720647269044245880069823977923080479 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130962585175581215405124623506945910591237725635082130561397258756246117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH3)) = N3.frac (19130962585175581215405124623506945910591237725635082130561397258756246117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130962585175581215405124623506945910591237725635082130561397258756246117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130962585175581215405124623506945910591237725635082130561397258756246117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH3)) = q11EdgeS005G029082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P07AtanDown ^ 2) 2 3 q11EdgeS005G029082P07AtanH3 q11EdgeS005G029082P07AtanH2 q11EdgeS005G029082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_46731d40ee74eebb : q11EdgeS005G029082P07AtanH1 = N3.frac (9636685758805998161000902201526579823390333079437268934027864732756601221928832000468770299873723) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanH1_exact : hsum (-q11EdgeS005G029082P07AtanDown ^ 2) 1 5 = q11EdgeS005G029082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge8 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (-15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P07AtanH1 = N3.frac (9636685758805998161000902201526579823390333079437268934027864732756601221928832000468770299873723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_46731d40ee74eebb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P07AtanH2 = N3.frac (19130962585175581215405124623506945910591237725635082130561397258756246117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_96e49d4121d2ea0c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15001906674459201121 : Int) * (19130962585175581215405124623506945910591237725635082130561397258756246117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-287000915295374804762136855579131164837714789035555381639396285054181495542356080140678297157 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH2) = N3.frac (-287000915295374804762136855579131164837714789035555381639396285054181495542356080140678297157) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-287000915295374804762136855579131164837714789035555381639396285054181495542356080140678297157 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636685758805998161000902201526579823390333079437268934027864732756601221928832000468770299873723 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH2)) = N3.frac (9636685758805998161000902201526579823390333079437268934027864732756601221928832000468770299873723) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636685758805998161000902201526579823390333079437268934027864732756601221928832000468770299873723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636685758805998161000902201526579823390333079437268934027864732756601221928832000468770299873723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH2)) = q11EdgeS005G029082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P07AtanDown ^ 2) 1 4 q11EdgeS005G029082P07AtanH2 q11EdgeS005G029082P07AtanH1 q11EdgeS005G029082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6fec8522bfe2259b : q11EdgeS005G029082P07AtanH0 = N3.frac (8737644325452035012480014012996613638970869115065919763324257178859951265494402096290585567777551807986999702308679472677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanH0_exact : hsum (-q11EdgeS005G029082P07AtanDown ^ 2) 0 6 = q11EdgeS005G029082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge8 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (-15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P07AtanH0 = N3.frac (8737644325452035012480014012996613638970869115065919763324257178859951265494402096290585567777551807986999702308679472677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6fec8522bfe2259b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P07AtanH1 = N3.frac (9636685758805998161000902201526579823390333079437268934027864732756601221928832000468770299873723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_46731d40ee74eebb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15001906674459201121 : Int) * (9636685758805998161000902201526579823390333079437268934027864732756601221928832000468770299873723 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-144568660404697634985919611234158443613865552497689759956366465579994552819328896642116905727084518278120821760043483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH1) = N3.frac (-144568660404697634985919611234158443613865552497689759956366465579994552819328896642116905727084518278120821760043483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-144568660404697634985919611234158443613865552497689759956366465579994552819328896642116905727084518278120821760043483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737644325452035012480014012996613638970869115065919763324257178859951265494402096290585567777551807986999702308679472677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH1)) = N3.frac (8737644325452035012480014012996613638970869115065919763324257178859951265494402096290585567777551807986999702308679472677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737644325452035012480014012996613638970869115065919763324257178859951265494402096290585567777551807986999702308679472677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737644325452035012480014012996613638970869115065919763324257178859951265494402096290585567777551807986999702308679472677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P07AtanDown ^ 2)) * q11EdgeS005G029082P07AtanH1)) = q11EdgeS005G029082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P07AtanDown ^ 2) 0 5 q11EdgeS005G029082P07AtanH1 q11EdgeS005G029082P07AtanH0 q11EdgeS005G029082P07AtanH1_exact hBridge33
theorem q11EdgeS005G029082P07AtanP0_exact : (q11EdgeS005G029082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G029082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fc6ef769059301f1 : q11EdgeS005G029082P07AtanP1 = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanP1_exact : (q11EdgeS005G029082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G029082P07AtanP1 = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc6ef769059301f1
  have hBridge2 : q11EdgeS005G029082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge10 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15001906674459201121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P07AtanP0 * (q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15001906674459201121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (15001906674459201121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P07AtanP0 * (q11EdgeS005G029082P07AtanDown ^ 2)) = q11EdgeS005G029082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P07AtanDown ^ 2) 0 q11EdgeS005G029082P07AtanP0 q11EdgeS005G029082P07AtanP1 q11EdgeS005G029082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_32879eb78965d8a3 : q11EdgeS005G029082P07AtanP2 = N3.frac (225057203869183526999887228777527656641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanP2_exact : (q11EdgeS005G029082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G029082P07AtanP2 = N3.frac (225057203869183526999887228777527656641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_32879eb78965d8a3
  have hBridge2 : q11EdgeS005G029082P07AtanP1 = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc6ef769059301f1
  have hBridge3 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge10 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15001906674459201121 : Int) * (15001906674459201121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (225057203869183526999887228777527656641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P07AtanP1 * (q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (225057203869183526999887228777527656641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225057203869183526999887228777527656641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (225057203869183526999887228777527656641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P07AtanP1 * (q11EdgeS005G029082P07AtanDown ^ 2)) = q11EdgeS005G029082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P07AtanDown ^ 2) 1 q11EdgeS005G029082P07AtanP1 q11EdgeS005G029082P07AtanP2 q11EdgeS005G029082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5e7e809bbd560c87 : q11EdgeS005G029082P07AtanP3 = N3.frac (3376287168860229496936322027598038995710422481572050294561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanP3_exact : (q11EdgeS005G029082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G029082P07AtanP3 = N3.frac (3376287168860229496936322027598038995710422481572050294561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5e7e809bbd560c87
  have hBridge2 : q11EdgeS005G029082P07AtanP2 = N3.frac (225057203869183526999887228777527656641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_32879eb78965d8a3
  have hBridge3 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge10 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225057203869183526999887228777527656641 : Int) * (15001906674459201121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3376287168860229496936322027598038995710422481572050294561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P07AtanP2 * (q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (3376287168860229496936322027598038995710422481572050294561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3376287168860229496936322027598038995710422481572050294561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3376287168860229496936322027598038995710422481572050294561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P07AtanP2 * (q11EdgeS005G029082P07AtanDown ^ 2)) = q11EdgeS005G029082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P07AtanDown ^ 2) 2 q11EdgeS005G029082P07AtanP2 q11EdgeS005G029082P07AtanP3 q11EdgeS005G029082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_292b3817c2e547ff : q11EdgeS005G029082P07AtanP4 = N3.frac (50650745013415236716019205656146658539750456841887323520759819137644791402881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanP4_exact : (q11EdgeS005G029082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G029082P07AtanP4 = N3.frac (50650745013415236716019205656146658539750456841887323520759819137644791402881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_292b3817c2e547ff
  have hBridge2 : q11EdgeS005G029082P07AtanP3 = N3.frac (3376287168860229496936322027598038995710422481572050294561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5e7e809bbd560c87
  have hBridge3 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge10 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3376287168860229496936322027598038995710422481572050294561 : Int) * (15001906674459201121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (50650745013415236716019205656146658539750456841887323520759819137644791402881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P07AtanP3 * (q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (50650745013415236716019205656146658539750456841887323520759819137644791402881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50650745013415236716019205656146658539750456841887323520759819137644791402881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (50650745013415236716019205656146658539750456841887323520759819137644791402881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P07AtanP3 * (q11EdgeS005G029082P07AtanDown ^ 2)) = q11EdgeS005G029082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P07AtanDown ^ 2) 3 q11EdgeS005G029082P07AtanP3 q11EdgeS005G029082P07AtanP4 q11EdgeS005G029082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_302132a3a2bcab5c : q11EdgeS005G029082P07AtanP5 = N3.frac (759857749683085138112983800783601483765113558932716034324140686988488896507982038239808117829601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanP5_exact : (q11EdgeS005G029082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G029082P07AtanP5 = N3.frac (759857749683085138112983800783601483765113558932716034324140686988488896507982038239808117829601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_302132a3a2bcab5c
  have hBridge2 : q11EdgeS005G029082P07AtanP4 = N3.frac (50650745013415236716019205656146658539750456841887323520759819137644791402881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_292b3817c2e547ff
  have hBridge3 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge10 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50650745013415236716019205656146658539750456841887323520759819137644791402881 : Int) * (15001906674459201121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (759857749683085138112983800783601483765113558932716034324140686988488896507982038239808117829601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P07AtanP4 * (q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (759857749683085138112983800783601483765113558932716034324140686988488896507982038239808117829601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (759857749683085138112983800783601483765113558932716034324140686988488896507982038239808117829601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (759857749683085138112983800783601483765113558932716034324140686988488896507982038239808117829601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P07AtanP4 * (q11EdgeS005G029082P07AtanDown ^ 2)) = q11EdgeS005G029082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P07AtanDown ^ 2) 4 q11EdgeS005G029082P07AtanP4 q11EdgeS005G029082P07AtanP5 q11EdgeS005G029082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_31465d9f4e5a533b : q11EdgeS005G029082P07AtanP6 = N3.frac (11399315046610223848822393537189319515026830227882808439228342017983876418524815249114418952754854391189326866182721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanP6_exact : (q11EdgeS005G029082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G029082P07AtanP6 = N3.frac (11399315046610223848822393537189319515026830227882808439228342017983876418524815249114418952754854391189326866182721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_31465d9f4e5a533b
  have hBridge2 : q11EdgeS005G029082P07AtanP5 = N3.frac (759857749683085138112983800783601483765113558932716034324140686988488896507982038239808117829601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_302132a3a2bcab5c
  have hBridge3 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3873229489 : Int) * (3873229489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15001906674459201121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P07AtanDown ^ 2) = (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanDown) := pow_two q11EdgeS005G029082P07AtanDown
  have hBridge10 : (q11EdgeS005G029082P07AtanDown ^ 2) = N3.frac (15001906674459201121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (759857749683085138112983800783601483765113558932716034324140686988488896507982038239808117829601 : Int) * (15001906674459201121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (11399315046610223848822393537189319515026830227882808439228342017983876418524815249114418952754854391189326866182721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P07AtanP5 * (q11EdgeS005G029082P07AtanDown ^ 2)) = N3.frac (11399315046610223848822393537189319515026830227882808439228342017983876418524815249114418952754854391189326866182721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11399315046610223848822393537189319515026830227882808439228342017983876418524815249114418952754854391189326866182721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (11399315046610223848822393537189319515026830227882808439228342017983876418524815249114418952754854391189326866182721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P07AtanP5 * (q11EdgeS005G029082P07AtanDown ^ 2)) = q11EdgeS005G029082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P07AtanDown ^ 2) 5 q11EdgeS005G029082P07AtanP5 q11EdgeS005G029082P07AtanP6 q11EdgeS005G029082P07AtanP5_exact hBridge19
def q11EdgeS005G029082P07AtanSeries : QI := ⟨((132969062311751835707247162668717001753260217657310789175191722696990360434265156841921298048800322553036833985180071688708786647126695322700116732240116231 : Rat) / (45045 * 2 ^ 507)), ((132969062328917260932953201800690521881455792997633009661316736981607171662223399119202000041413457859677277719111912834976772830030401821155778854551111161 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G029082P07AtanShifted : QI := ⟨((847211976044364978062660933418766585463834157886601372157272906206334142281500657458520178904436915969644221454915277396836521961070206008663345201185898691972232899818839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((169442395209200400116251127871866658978841714541773073629109489237025077214016680875168747282782741311379638646403374965973945829568682682244863990558625186198919684273493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G029082P07AtanPositive : QI := ⟨((396020812272745325713167051519378420536037016267111852100572696472755615026820761815471046362234039730775557300809835346775790875991182928280130442513028723554130113874603 : Rat) / (859165191650390625 * 2 ^ 507)), ((1980104061365363651093429589998193779794564875179649379770654540956095310954075402410443580999055715152064186339550453900729403429920402768974456024298677468736813913508521 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G029082P07AtanValue : QI := ⟨((-1209576558081 : Rat) / 1099511627776), ((-1209576558079 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e96fa0dca8decb33 : q11EdgeS005G029082P07AtanSeries.lo = N3.frac (132969062311751835707247162668717001753260217657310789175191722696990360434265156841921298048800322553036833985180071688708786647126695322700116732240116231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_013afd8cfd94b19a : q11EdgeS005G029082P07AtanSeries.hi = N3.frac (132969062328917260932953201800690521881455792997633009661316736981607171662223399119202000041413457859677277719111912834976772830030401821155778854551111161) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanSeries_exact : atser q11EdgeS005G029082P07AtanRatio = q11EdgeS005G029082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082P07AtanRatio q11EdgeS005G029082P07AtanDown q11EdgeS005G029082P07AtanUp q11EdgeS005G029082P07AtanH0 q11EdgeS005G029082P07AtanP6 q11EdgeS005G029082P07AtanSeries
    q11EdgeS005G029082P07AtanDown_exact q11EdgeS005G029082P07AtanUp_exact q11EdgeS005G029082P07AtanH0_exact q11EdgeS005G029082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P07AtanDown = N3.frac (3873229489) (549755813888) := by simp only [q11EdgeS005G029082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P07AtanUp = N3.frac (7746458979) (1099511627776) := by simp only [q11EdgeS005G029082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P07AtanH0 = N3.frac (8737644325452035012480014012996613638970869115065919763324257178859951265494402096290585567777551807986999702308679472677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6fec8522bfe2259b
  have hBridge7 : q11EdgeS005G029082P07AtanP6 = N3.frac (11399315046610223848822393537189319515026830227882808439228342017983876418524815249114418952754854391189326866182721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_31465d9f4e5a533b
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (3873229489 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G029082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3873229489 : Int) * (8737644325452035012480014012996613638970869115065919763324257178859951265494402096290585567777551807986999702308679472677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (33842901665734335265398073298271713203601569868432654606215413574180310642615786363776113534193821854920512975616198714221526172053 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanH0) = N3.frac (33842901665734335265398073298271713203601569868432654606215413574180310642615786363776113534193821854920512975616198714221526172053) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3873229489 : Int) * (11399315046610223848822393537189319515026830227882808439228342017983876418524815249114418952754854391189326866182721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (44152163192932128500149972571804690521445097464832283682957278708632918470762020301146848622910599815855642600158871839459569 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanP6) = N3.frac (44152163192932128500149972571804690521445097464832283682957278708632918470762020301146848622910599815855642600158871839459569) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (44152163192932128500149972571804690521445097464832283682957278708632918470762020301146848622910599815855642600158871839459569 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (44152163192932128500149972571804690521445097464832283682957278708632918470762020301146848622910599815855642600158871839459569 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanP6) / (13 : Rat)) = N3.frac (44152163192932128500149972571804690521445097464832283682957278708632918470762020301146848622910599815855642600158871839459569) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((33842901665734335265398073298271713203601569868432654606215413574180310642615786363776113534193821854920512975616198714221526172053 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (44152163192932128500149972571804690521445097464832283682957278708632918470762020301146848622910599815855642600158871839459569 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (132969062311751835707247162668717001753260217657310789175191722696990360434265156841921298048800322553036833985180071688708786647126695322700116732240116231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanH0) - ((q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanP6) / (13 : Rat))) = N3.frac (132969062311751835707247162668717001753260217657310789175191722696990360434265156841921298048800322553036833985180071688708786647126695322700116732240116231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((33842901665734335265398073298271713203601569868432654606215413574180310642615786363776113534193821854920512975616198714221526172053 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (44152163192932128500149972571804690521445097464832283682957278708632918470762020301146848622910599815855642600158871839459569 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (132969062311751835707247162974691492680279868163350099097798228010604885865552882764815239499626447555417634672127732645479243371006298541801098579694929401 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanH0) + ((q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanP6) / (13 : Rat))) = N3.frac (132969062311751835707247162974691492680279868163350099097798228010604885865552882764815239499626447555417634672127732645479243371006298541801098579694929401) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((7746458979 : Int) * 549755813888 - (3873229489 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082P07AtanUp - q11EdgeS005G029082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((132969062311751835707247162974691492680279868163350099097798228010604885865552882764815239499626447555417634672127732645479243371006298541801098579694929401 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (132969062328917260932953201800690521881455792997633009661316736981607171662223399119202000041413457859677277719111912834976772830030401821155778854551111161 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanH0) + ((q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P07AtanUp - q11EdgeS005G029082P07AtanDown)) = N3.frac (132969062328917260932953201800690521881455792997633009661316736981607171662223399119202000041413457859677277719111912834976772830030401821155778854551111161) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G029082P07AtanSeries.lo = N3.frac (132969062311751835707247162668717001753260217657310789175191722696990360434265156841921298048800322553036833985180071688708786647126695322700116732240116231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e96fa0dca8decb33
  have hBridge52 : q11EdgeS005G029082P07AtanSeries.hi = N3.frac (132969062328917260932953201800690521881455792997633009661316736981607171662223399119202000041413457859677277719111912834976772830030401821155778854551111161) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_013afd8cfd94b19a
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (132969062311751835707247162668717001753260217657310789175191722696990360434265156841921298048800322553036833985180071688708786647126695322700116732240116231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (132969062311751835707247162668717001753260217657310789175191722696990360434265156841921298048800322553036833985180071688708786647126695322700116732240116231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanH0) - ((q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanP6) / (13 : Rat))) = q11EdgeS005G029082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (132969062328917260932953201800690521881455792997633009661316736981607171662223399119202000041413457859677277719111912834976772830030401821155778854551111161 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (132969062328917260932953201800690521881455792997633009661316736981607171662223399119202000041413457859677277719111912834976772830030401821155778854551111161 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanH0) + ((q11EdgeS005G029082P07AtanDown * q11EdgeS005G029082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P07AtanUp - q11EdgeS005G029082P07AtanDown)) = q11EdgeS005G029082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e10701ec2466bce0 : q11EdgeS005G029082P07AtanShifted.lo = N3.frac (847211976044364978062660933418766585463834157886601372157272906206334142281500657458520178904436915969644221454915277396836521961070206008663345201185898691972232899818839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3840d9ae0a16411b : q11EdgeS005G029082P07AtanShifted.hi = N3.frac (169442395209200400116251127871866658978841714541773073629109489237025077214016680875168747282782741311379638646403374965973945829568682682244863990558625186198919684273493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanShifted_exact : atanS q11EdgeS005G029082P07AtanReduced = q11EdgeS005G029082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082P07AtanReduced q11EdgeS005G029082P07AtanRatio q11EdgeS005G029082P07AtanIndex q11EdgeS005G029082P07AtanSeries q11EdgeS005G029082P07AtanShifted
    q11EdgeS005G029082P07AtanIndex_exact q11EdgeS005G029082P07AtanRatio_exact q11EdgeS005G029082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P07AtanSeries.lo = N3.frac (132969062311751835707247162668717001753260217657310789175191722696990360434265156841921298048800322553036833985180071688708786647126695322700116732240116231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e96fa0dca8decb33
  have hBridge9 : q11EdgeS005G029082P07AtanSeries.hi = N3.frac (132969062328917260932953201800690521881455792997633009661316736981607171662223399119202000041413457859677277719111912834976772830030401821155778854551111161) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_013afd8cfd94b19a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (132969062311751835707247162668717001753260217657310789175191722696990360434265156841921298048800322553036833985180071688708786647126695322700116732240116231 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (847211976044364978062660933418766585463834157886601372157272906206334142281500657458520178904436915969644221454915277396836521961070206008663345201185898691972232899818839 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G029082P07AtanSeries.lo) = N3.frac (847211976044364978062660933418766585463834157886601372157272906206334142281500657458520178904436915969644221454915277396836521961070206008663345201185898691972232899818839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (132969062328917260932953201800690521881455792997633009661316736981607171662223399119202000041413457859677277719111912834976772830030401821155778854551111161 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (169442395209200400116251127871866658978841714541773073629109489237025077214016680875168747282782741311379638646403374965973945829568682682244863990558625186198919684273493 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G029082P07AtanSeries.hi) = N3.frac (169442395209200400116251127871866658978841714541773073629109489237025077214016680875168747282782741311379638646403374965973945829568682682244863990558625186198919684273493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082P07AtanShifted.lo = N3.frac (847211976044364978062660933418766585463834157886601372157272906206334142281500657458520178904436915969644221454915277396836521961070206008663345201185898691972232899818839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e10701ec2466bce0
  have hBridge21 : q11EdgeS005G029082P07AtanShifted.hi = N3.frac (169442395209200400116251127871866658978841714541773073629109489237025077214016680875168747282782741311379638646403374965973945829568682682244863990558625186198919684273493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3840d9ae0a16411b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (847211976044364978062660933418766585463834157886601372157272906206334142281500657458520178904436915969644221454915277396836521961070206008663345201185898691972232899818839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (847211976044364978062660933418766585463834157886601372157272906206334142281500657458520178904436915969644221454915277396836521961070206008663345201185898691972232899818839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G029082P07AtanSeries.lo) = q11EdgeS005G029082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (169442395209200400116251127871866658978841714541773073629109489237025077214016680875168747282782741311379638646403374965973945829568682682244863990558625186198919684273493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (169442395209200400116251127871866658978841714541773073629109489237025077214016680875168747282782741311379638646403374965973945829568682682244863990558625186198919684273493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G029082P07AtanSeries.hi) = q11EdgeS005G029082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d5b8f5dd7ef02e57 : q11EdgeS005G029082P07AtanPositive.lo = N3.frac (396020812272745325713167051519378420536037016267111852100572696472755615026820761815471046362234039730775557300809835346775790875991182928280130442513028723554130113874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9833ff853fce0035 : q11EdgeS005G029082P07AtanPositive.hi = N3.frac (1980104061365363651093429589998193779794564875179649379770654540956095310954075402410443580999055715152064186339550453900729403429920402768974456024298677468736813913508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P07AtanPositive_exact : atanP q11EdgeS005G029082P07AtanMagnitude = q11EdgeS005G029082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082P07AtanMagnitude q11EdgeS005G029082P07AtanReduced q11EdgeS005G029082P07AtanShifted q11EdgeS005G029082P07AtanPositive
    q11EdgeS005G029082P07AtanReduced_exact q11EdgeS005G029082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P07AtanMagnitude = N3.frac (266796847883149733) (135756331031250000) := by simp only [q11EdgeS005G029082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (135756331031250000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 135756331031250000 < (266796847883149733 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G029082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G029082P07AtanShifted.lo = N3.frac (847211976044364978062660933418766585463834157886601372157272906206334142281500657458520178904436915969644221454915277396836521961070206008663345201185898691972232899818839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e10701ec2466bce0
  have hBridge24 : q11EdgeS005G029082P07AtanShifted.hi = N3.frac (169442395209200400116251127871866658978841714541773073629109489237025077214016680875168747282782741311379638646403374965973945829568682682244863990558625186198919684273493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3840d9ae0a16411b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (169442395209200400116251127871866658978841714541773073629109489237025077214016680875168747282782741311379638646403374965973945829568682682244863990558625186198919684273493 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (396020812272745325713167051519378420536037016267111852100572696472755615026820761815471046362234039730775557300809835346775790875991182928280130442513028723554130113874603 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082P07AtanShifted.hi) = N3.frac (396020812272745325713167051519378420536037016267111852100572696472755615026820761815471046362234039730775557300809835346775790875991182928280130442513028723554130113874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (847211976044364978062660933418766585463834157886601372157272906206334142281500657458520178904436915969644221454915277396836521961070206008663345201185898691972232899818839 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1980104061365363651093429589998193779794564875179649379770654540956095310954075402410443580999055715152064186339550453900729403429920402768974456024298677468736813913508521 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082P07AtanShifted.lo) = N3.frac (1980104061365363651093429589998193779794564875179649379770654540956095310954075402410443580999055715152064186339550453900729403429920402768974456024298677468736813913508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G029082P07AtanPositive.lo = N3.frac (396020812272745325713167051519378420536037016267111852100572696472755615026820761815471046362234039730775557300809835346775790875991182928280130442513028723554130113874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5b8f5dd7ef02e57
  have hBridge46 : q11EdgeS005G029082P07AtanPositive.hi = N3.frac (1980104061365363651093429589998193779794564875179649379770654540956095310954075402410443580999055715152064186339550453900729403429920402768974456024298677468736813913508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9833ff853fce0035
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (396020812272745325713167051519378420536037016267111852100572696472755615026820761815471046362234039730775557300809835346775790875991182928280130442513028723554130113874603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (396020812272745325713167051519378420536037016267111852100572696472755615026820761815471046362234039730775557300809835346775790875991182928280130442513028723554130113874603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082P07AtanShifted.hi) = q11EdgeS005G029082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1980104061365363651093429589998193779794564875179649379770654540956095310954075402410443580999055715152064186339550453900729403429920402768974456024298677468736813913508521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1980104061365363651093429589998193779794564875179649379770654540956095310954075402410443580999055715152064186339550453900729403429920402768974456024298677468736813913508521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082P07AtanShifted.lo) = q11EdgeS005G029082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G029082P07AtanValue_exact : atanI q11EdgeS005G029082P07AtanArgument = q11EdgeS005G029082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082P07AtanArgument q11EdgeS005G029082P07AtanMagnitude q11EdgeS005G029082P07AtanPositive q11EdgeS005G029082P07AtanValue
    q11EdgeS005G029082P07AtanMagnitude_exact q11EdgeS005G029082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P07AtanArgument = N3.frac (-266796847883149733) (135756331031250000) := by simp only [q11EdgeS005G029082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (135756331031250000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-266796847883149733 : Int) * 1 < (0 : Int) * 135756331031250000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P07AtanPositive.lo = N3.frac (396020812272745325713167051519378420536037016267111852100572696472755615026820761815471046362234039730775557300809835346775790875991182928280130442513028723554130113874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5b8f5dd7ef02e57
  have hBridge10 : q11EdgeS005G029082P07AtanPositive.hi = N3.frac (1980104061365363651093429589998193779794564875179649379770654540956095310954075402410443580999055715152064186339550453900729403429920402768974456024298677468736813913508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9833ff853fce0035
  have hBridge11 : (-q11EdgeS005G029082P07AtanPositive.hi) = N3.frac (-1980104061365363651093429589998193779794564875179649379770654540956095310954075402410443580999055715152064186339550453900729403429920402768974456024298677468736813913508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1980104061365363651093429589998193779794564875179649379770654540956095310954075402410443580999055715152064186339550453900729403429920402768974456024298677468736813913508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1209576558081 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1980104061365363651093429589998193779794564875179649379770654540956095310954075402410443580999055715152064186339550453900729403429920402768974456024298677468736813913508521 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 399239876078787864698622616035570080097388531089652459179628430607216807084484242964601006916053585690462561780568744261250568941657238555349725260626383422241200043720704 rfl
  have hInt14 : (-1980104061365363651093429589998193779794564875179649379770654540956095310954075402410443580999055715152064186339550453900729403429920402768974456024298677468736813913508521 : Int) * 1099511627776 < ((-1209576558081 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1400685416068205672102453188329654575805915191615545947098140852545741528597260939221884604763882361072985810857687400741315243083604083833409839256749616577758799956279295 rfl
  have hBridge15 : (rdn (-q11EdgeS005G029082P07AtanPositive.hi)) = N3.frac (-1209576558081) 1099511627776 := root129_rdn_cert (-1209576558081 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G029082P07AtanPositive.lo) = N3.frac (-396020812272745325713167051519378420536037016267111852100572696472755615026820761815471046362234039730775557300809835346775790875991182928280130442513028723554130113874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (396020812272745325713167051519378420536037016267111852100572696472755615026820761815471046362234039730775557300809835346775790875991182928280130442513028723554130113874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1209576558079 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (-396020812272745325713167051519378420536037016267111852100572696472755615026820761815471046362234039730775557300809835346775790875991182928280130442513028723554130113874603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 79847977590604124768954535388167818078583240430276426719754854330415829429403847514161459938309894784840415958598276268338370611939058956360282716770886446035013124227071 rfl
  have hInt19 : (-396020812272745325713167051519378420536037016267111852100572696472755615026820761815471046362234039730775557300809835346775790875991182928280130442513028723554130113874603 : Int) * 1099511627776 ≤ (-1209576558079 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 280137080838794582591260625484877113102077504110763254535799002300175837706945188923135662397677294567849258569052952732174791793113205521391630186704313553964986875772928 rfl
  have hBridge20 : (rup (-q11EdgeS005G029082P07AtanPositive.lo)) = N3.frac (-1209576558079) 1099511627776 := root129_rup_cert (-1209576558079 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082P07AtanValue.lo = N3.frac (-1209576558081) (1099511627776) := by simp only [q11EdgeS005G029082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G029082P07AtanValue.hi = N3.frac (-1209576558079) (1099511627776) := by simp only [q11EdgeS005G029082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1209576558081 : Int) * 1099511627776 = (-1209576558081 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G029082P07AtanPositive.hi)) = q11EdgeS005G029082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1209576558079 : Int) * 1099511627776 = (-1209576558079 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G029082P07AtanPositive.lo)) = q11EdgeS005G029082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G029082P07 : EV := ⟨⟨((33768413483 : Rat) / 137438953472), ((135073653937 : Rat) / 549755813888)⟩, ⟨((240466934605 : Rat) / 1099511627776), ((480933869223 : Rat) / 2199023255552)⟩, ⟨((-1209576558081 : Rat) / 1099511627776), ((-1209576558079 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G029082P07AtU_exact : edge q11EdgeS005G029082P07U q11EdgeS005G029082Y = q11EdgeS005G029082P07 := by
  refine q11Edge082_exact q11EdgeS005G029082P07U q11EdgeS005G029082Y q11EdgeS005G029082P07LogArgument q11EdgeS005G029082P07AtanArgument q11EdgeS005G029082P07LogValue q11EdgeS005G029082P07AtanValue q11EdgeS005G029082P07
    q11EdgeS005G029082P07LogArgument_exact q11EdgeS005G029082P07AtanArgument_exact q11EdgeS005G029082P07LogValue_exact q11EdgeS005G029082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P07U = N3.frac (-266796847883149733) (240545579425305625) := by simp only [q11EdgeS005G029082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (240545579425305625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-266796847883149733 : Int) * 1 < (0 : Int) * 240545579425305625 := by decide +kernel
  have hBridge19 : q11EdgeS005G029082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082P07LogValue.lo = N3.frac (240466934605) (549755813888) := by simp only [q11EdgeS005G029082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082P07LogValue.hi = N3.frac (480933869223) (1099511627776) := by simp only [q11EdgeS005G029082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (240466934605 : Int) * (1099511627776 : Int) = (240466934605 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.lo) = N3.frac (240466934605) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (480933869223 : Int) * (2199023255552 : Int) = (480933869223 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.hi) = N3.frac (480933869223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082P07AtanValue.lo = N3.frac (-1209576558081) (1099511627776) := by simp only [q11EdgeS005G029082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082P07AtanValue.hi = N3.frac (-1209576558079) (1099511627776) := by simp only [q11EdgeS005G029082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((480933869223 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1718089386329 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1718089386329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (240545579425305625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (528965323176477764700078080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-266796847883149733 : Int) * (-1718089386329 : Int) * (528965323176477764700078080000 : Int) = (458380832654072287469590200157 : Int) * 240545579425305625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.hi) - (1 : Rat))) = N3.frac (458380832654072287469590200157) (528965323176477764700078080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (-1209576558081 : Int) * (26448266158823888235003904 : Int) = (-16420767562648422825103125 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082P07AtanValue.lo) = N3.frac (-16420767562648422825103125) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (528965323176477764700078080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (528965323176477764700078080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((458380832654072287469590200157 : Int) * 26448266158823888235003904 + (-16420767562648422825103125 : Int) * 528965323176477764700078080000) * (528965323176477764700078080000 : Int) = (129965481401103830967527700157 : Int) * 528965323176477764700078080000 * 26448266158823888235003904 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P07AtanValue.lo)) = N3.frac (129965481401103830967527700157) (528965323176477764700078080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((240466934605 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-859044693171 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.lo) - (1 : Rat)) = N3.frac (-859044693171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (240545579425305625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (264482661588238882350039040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-266796847883149733 : Int) * (-859044693171 : Int) * (264482661588238882350039040000 : Int) = (229190416328770323246035573343 : Int) * 240545579425305625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.lo) - (1 : Rat))) = N3.frac (229190416328770323246035573343) (264482661588238882350039040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (-1209576558079 : Int) * (26448266158823888235003904 : Int) = (-16420767562621271558896875 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082P07AtanValue.hi) = N3.frac (-16420767562621271558896875) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (264482661588238882350039040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (264482661588238882350039040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((229190416328770323246035573343 : Int) * 26448266158823888235003904 + (-16420767562621271558896875 : Int) * 264482661588238882350039040000) * (264482661588238882350039040000 : Int) = (64982740702557607657066823343 : Int) * 264482661588238882350039040000 * 26448266158823888235003904 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P07AtanValue.hi)) = N3.frac (64982740702557607657066823343) (264482661588238882350039040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (528965323176477764700078080000 : Nat) := by decide +kernel
  have hInt79 : (270147307864 : Int) * 528965323176477764700078080000 ≤ (129965481401103830967527700157 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (129965481401103830967527700157 : Int) * 1099511627776 < ((270147307864 : Int)+1) * 528965323176477764700078080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P07AtanValue.lo))) = N3.frac (270147307864) 1099511627776 := root129_rdn_cert (270147307864 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (264482661588238882350039040000 : Nat) := by decide +kernel
  have hInt83 : ((270147307874 : Int)-1) * 264482661588238882350039040000 < (64982740702557607657066823343 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (64982740702557607657066823343 : Int) * 1099511627776 ≤ (270147307874 : Int) * 264482661588238882350039040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P07AtanValue.hi))) = N3.frac (270147307874) 1099511627776 := root129_rup_cert (270147307874 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082P07.g.lo = N3.frac (33768413483) (137438953472) := by simp only [q11EdgeS005G029082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (270147307864 : Int) * 137438953472 = (33768413483 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P07AtanValue.lo))) = q11EdgeS005G029082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082P07.g.hi = N3.frac (135073653937) (549755813888) := by simp only [q11EdgeS005G029082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (270147307874 : Int) * 549755813888 = (135073653937 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P07AtanValue.hi))) = q11EdgeS005G029082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082P07.l.lo = N3.frac (240466934605) (1099511627776) := by simp only [q11EdgeS005G029082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (240466934605 : Int) * 1099511627776 = (240466934605 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.lo) = q11EdgeS005G029082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082P07.l.hi = N3.frac (480933869223) (2199023255552) := by simp only [q11EdgeS005G029082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (480933869223 : Int) * 2199023255552 = (480933869223 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P07LogValue.hi) = q11EdgeS005G029082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082P07.a.lo = N3.frac (-1209576558081) (1099511627776) := by simp only [q11EdgeS005G029082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1209576558081 : Int) * 1099511627776 = (-1209576558081 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082P07AtanValue.lo = q11EdgeS005G029082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082P07.a.hi = N3.frac (-1209576558079) (1099511627776) := by simp only [q11EdgeS005G029082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1209576558079 : Int) * 1099511627776 = (-1209576558079 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082P07AtanValue.hi = q11EdgeS005G029082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082P07_exact : edge (q11EdgeS005G029082X - pinnedEdge 7) q11EdgeS005G029082Y = q11EdgeS005G029082P07 := by
  rw [q11EdgeS005G029082P07U_exact]
  exact q11EdgeS005G029082P07AtU_exact

end Li2Lean.P0.Q11Data
end
