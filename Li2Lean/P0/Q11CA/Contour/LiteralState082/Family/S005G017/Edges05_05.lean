/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G017.Coordinates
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

def q11EdgeS005G017082P05U : Rat := ((-730479614470341639347 : Rat) / 2271122331711218922500)
def q11EdgeS005G017082P05LogArgument : Rat := ((5928869291985990924214275051819623418586409 : Rat) / 5157996645597403915744849050722061006250000)
def q11EdgeS005G017082P05AtanArgument : Rat := ((-730479614470341639347 : Rat) / 2322771797837500000000)
theorem q11EdgeS005G017082P05U_exact : q11EdgeS005G017082X - pinnedEdge 5 = q11EdgeS005G017082P05U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 32 - (28 : Int) * 4542244663422437845000) * (2271122331711218922500 : Int) = (-730479614470341639347 : Int) * 4542244663422437845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X - pinnedEdge 5) = N3.frac (-730479614470341639347) (2271122331711218922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082P05U = N3.frac (-730479614470341639347) (2271122331711218922500) := by simp only [q11EdgeS005G017082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-730479614470341639347 : Int) * 2271122331711218922500 = (-730479614470341639347 : Int) * 2271122331711218922500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X - pinnedEdge 5) = q11EdgeS005G017082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082P05LogArgument_exact : q11EdgeS005G017082P05U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082P05LogArgument := by
  have hBridge1 : q11EdgeS005G017082P05U = N3.frac (-730479614470341639347) (2271122331711218922500) := by simp only [q11EdgeS005G017082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-730479614470341639347 : Int) * (-730479614470341639347 : Int) * (5157996645597403915744849050722061006250000 : Int) = (533600467156738954537868801819623418586409 : Int) * 2271122331711218922500 * 2271122331711218922500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P05U * q11EdgeS005G017082P05U) = N3.frac (533600467156738954537868801819623418586409) (5157996645597403915744849050722061006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05U ^ 2) = (q11EdgeS005G017082P05U * q11EdgeS005G017082P05U) := pow_two q11EdgeS005G017082P05U
  have hBridge8 : (q11EdgeS005G017082P05U ^ 2) = N3.frac (533600467156738954537868801819623418586409) (5157996645597403915744849050722061006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (825279463295584626519175848115529761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (929108719135000000 : Int) * (929108719135000000 : Int) * (825279463295584626519175848115529761 : Int) = (863243011972680315148225000000000000 : Int) * 908448932684487569 * 908448932684487569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G017082Y * q11EdgeS005G017082Y) = N3.frac (863243011972680315148225000000000000) (825279463295584626519175848115529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G017082Y ^ 2) = (q11EdgeS005G017082Y * q11EdgeS005G017082Y) := pow_two q11EdgeS005G017082Y
  have hBridge16 : (q11EdgeS005G017082Y ^ 2) = N3.frac (863243011972680315148225000000000000) (825279463295584626519175848115529761) := hBridge15.trans hBridge14
  have hInt17 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (825279463295584626519175848115529761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((533600467156738954537868801819623418586409 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 5157996645597403915744849050722061006250000) * (5157996645597403915744849050722061006250000 : Int) = (5928869291985990924214275051819623418586409 : Int) * 5157996645597403915744849050722061006250000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082P05U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (5928869291985990924214275051819623418586409) (5157996645597403915744849050722061006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082P05LogArgument = N3.frac (5928869291985990924214275051819623418586409) (5157996645597403915744849050722061006250000) := by simp only [q11EdgeS005G017082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5928869291985990924214275051819623418586409 : Int) * 5157996645597403915744849050722061006250000 = (5928869291985990924214275051819623418586409 : Int) * 5157996645597403915744849050722061006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082P05U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082P05AtanArgument_exact : q11EdgeS005G017082P05U / q11EdgeS005G017082Y = q11EdgeS005G017082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G017082P05U = N3.frac (-730479614470341639347) (2271122331711218922500) := by simp only [q11EdgeS005G017082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-730479614470341639347 : Int) * 908448932684487569 * (2322771797837500000000 : Int) = (-730479614470341639347 : Int) * 2271122331711218922500 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P05U / q11EdgeS005G017082Y) = N3.frac (-730479614470341639347) (2322771797837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082P05AtanArgument = N3.frac (-730479614470341639347) (2322771797837500000000) := by simp only [q11EdgeS005G017082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-730479614470341639347 : Int) * 2322771797837500000000 = (-730479614470341639347 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P05U / q11EdgeS005G017082Y) = q11EdgeS005G017082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082P05LogK : Int := 0
def q11EdgeS005G017082P05LogDown : Rat := ((315958945595 : Rat) / 274877906944)
def q11EdgeS005G017082P05LogUp : Rat := ((1263835782381 : Rat) / 1099511627776)
def q11EdgeS005G017082P05LogY : Rat := ((41081038651 : Rat) / 590836852539)
theorem q11EdgeS005G017082P05LogK_exact : logRed q11EdgeS005G017082P05LogArgument = q11EdgeS005G017082P05LogK := by
  have hBridge1 : q11EdgeS005G017082P05LogArgument = N3.frac (5928869291985990924214275051819623418586409) (5157996645597403915744849050722061006250000) := by simp only [q11EdgeS005G017082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5157996645597403915744849050722061006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-152044385960262732725050200485466951705511 : Int) * 5928869291985990924214275051819623418586409 + (174767715622323893411777074836415352552844 : Int) * 5157996645597403915744849050722061006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082P05LogArgument.num = (5928869291985990924214275051819623418586409 : Int) ∧ q11EdgeS005G017082P05LogArgument.den = (5157996645597403915744849050722061006250000 : Nat) := N3.canonical hInt2 (-152044385960262732725050200485466951705511) (174767715622323893411777074836415352552844) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5928869291985990924214275051819623418586409 := by decide +kernel
  have hInt6 : (5928869291985990924214275051819623418586409 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5928869291985990924214275051819623418586409 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 5157996645597403915744849050722061006250000 := by decide +kernel
  have hInt9 : (5157996645597403915744849050722061006250000 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 5157996645597403915744849050722061006250000 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10315993291194807831489698101444122012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5928869291985990924214275051819623418586409 : Int) * 1 * (10315993291194807831489698101444122012500000 : Int) = (5928869291985990924214275051819623418586409 : Int) * 5157996645597403915744849050722061006250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P05LogArgument / pow2z (1 : Int)) = N3.frac (5928869291985990924214275051819623418586409) (10315993291194807831489698101444122012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10315993291194807831489698101444122012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (5928869291985990924214275051819623418586409 : Int) * 3 ≤ (4 : Int) * 10315993291194807831489698101444122012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (10315993291194807831489698101444122012500000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (5928869291985990924214275051819623418586409 : Int) * 3 < (2 : Int) * 10315993291194807831489698101444122012500000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G017082P05LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 141 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5928869291985990924214275051819623418586409 : Int) - (Nat.log2 5157996645597403915744849050722061006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G017082P05LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G017082P05LogDown_exact : rdn (q11EdgeS005G017082P05LogArgument / pow2z q11EdgeS005G017082P05LogK) = q11EdgeS005G017082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P05LogArgument = N3.frac (5928869291985990924214275051819623418586409) (5157996645597403915744849050722061006250000) := by simp only [q11EdgeS005G017082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5928869291985990924214275051819623418586409 : Int) * 1 * (5157996645597403915744849050722061006250000 : Int) = (5928869291985990924214275051819623418586409 : Int) * 5157996645597403915744849050722061006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P05LogArgument / pow2z q11EdgeS005G017082P05LogK) = N3.frac (5928869291985990924214275051819623418586409) (5157996645597403915744849050722061006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5157996645597403915744849050722061006250000 : Nat) := by decide +kernel
  have hInt17 : (1263835782380 : Int) * 5157996645597403915744849050722061006250000 ≤ (5928869291985990924214275051819623418586409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5928869291985990924214275051819623418586409 : Int) * 1099511627776 < ((1263835782380 : Int)+1) * 5157996645597403915744849050722061006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082P05LogArgument / pow2z q11EdgeS005G017082P05LogK)) = N3.frac (1263835782380) 1099511627776 := root129_rdn_cert (1263835782380 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P05LogDown = N3.frac (315958945595) (274877906944) := by simp only [q11EdgeS005G017082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1263835782380 : Int) * 274877906944 = (315958945595 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082P05LogArgument / pow2z q11EdgeS005G017082P05LogK)) = q11EdgeS005G017082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P05LogUp_exact : rup (q11EdgeS005G017082P05LogArgument / pow2z q11EdgeS005G017082P05LogK) = q11EdgeS005G017082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P05LogArgument = N3.frac (5928869291985990924214275051819623418586409) (5157996645597403915744849050722061006250000) := by simp only [q11EdgeS005G017082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5928869291985990924214275051819623418586409 : Int) * 1 * (5157996645597403915744849050722061006250000 : Int) = (5928869291985990924214275051819623418586409 : Int) * 5157996645597403915744849050722061006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P05LogArgument / pow2z q11EdgeS005G017082P05LogK) = N3.frac (5928869291985990924214275051819623418586409) (5157996645597403915744849050722061006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5157996645597403915744849050722061006250000 : Nat) := by decide +kernel
  have hInt17 : ((1263835782381 : Int)-1) * 5157996645597403915744849050722061006250000 < (5928869291985990924214275051819623418586409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5928869291985990924214275051819623418586409 : Int) * 1099511627776 ≤ (1263835782381 : Int) * 5157996645597403915744849050722061006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082P05LogArgument / pow2z q11EdgeS005G017082P05LogK)) = N3.frac (1263835782381) 1099511627776 := root129_rup_cert (1263835782381 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P05LogUp = N3.frac (1263835782381) (1099511627776) := by simp only [q11EdgeS005G017082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1263835782381 : Int) * 1099511627776 = (1263835782381 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082P05LogArgument / pow2z q11EdgeS005G017082P05LogK)) = q11EdgeS005G017082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P05LogY_exact : logCoordinate q11EdgeS005G017082P05LogDown = q11EdgeS005G017082P05LogY := by
  have hBridge1 : q11EdgeS005G017082P05LogDown = N3.frac (315958945595) (274877906944) := by simp only [q11EdgeS005G017082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((315958945595 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (41081038651 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082P05LogDown - (1 : Rat)) = N3.frac (41081038651) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((315958945595 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (590836852539 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P05LogDown + (1 : Rat)) = N3.frac (590836852539) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41081038651 : Int) * 274877906944 * (590836852539 : Int) = (41081038651 : Int) * 274877906944 * (590836852539 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082P05LogDown - (1 : Rat)) / (q11EdgeS005G017082P05LogDown + (1 : Rat))) = N3.frac (41081038651) (590836852539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082P05LogDown = ((q11EdgeS005G017082P05LogDown - (1 : Rat)) / (q11EdgeS005G017082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082P05LogDown = N3.frac (41081038651) (590836852539) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41081038651 : Int) * 590836852539 = (41081038651 : Int) * 590836852539 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082P05LogDown = q11EdgeS005G017082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082P05LogH0 : Rat := ((1999115187993512599319331373190839143290063051181707198944603919882416415115406191065923797962899302970601119920591285932 : Rat) / 1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385)
def q11EdgeS005G017082P05LogH1 : Rat := ((1911359411596951858493852543644417847421903668641056583181844602525553641400668131004807117883947 : Rat) / 5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185)
def q11EdgeS005G017082P05LogH2 : Rat := ((3286994199571887823674275838726962970591746281011774375777786337446745952 : Rat) / 16378200564976136138866192345994459677670823372514180523948905972385822985)
def q11EdgeS005G017082P05LogH3 : Rat := ((1345548531148075515370994164656617675362787110471 : Rat) / 9383417260673206036991678191095336336766627464957)
def q11EdgeS005G017082P05LogH4 : Rat := ((428350990569990771256660 : Rat) / 3839970049500112338211731)
def q11EdgeS005G017082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P05LogP1 : Rat := ((1687651736644955899801 : Rat) / 349088186318192030746521)
def q11EdgeS005G017082P05LogP2 : Rat := ((2848168384200735584301167521760117551839601 : Rat) / 121862561826924753727164651832406965412553603441)
def q11EdgeS005G017082P05LogP3 : Rat := ((4806716319853629384339785405904319150697806484119579125779819401 : Rat) / 42540780688249704256795304794790804357586554214322546815451703824378761)
def q11EdgeS005G017082P05LogP4 : Rat := ((8112063144760628945540998914334328819361466900267044041213989938212870513579231839201 : Rat) / 14850483975021058170777707808672820941281092743253850732696330343270539232473208842153887040481)
def q11EdgeS005G017082P05LogP5 : Rat := ((13690337454028817729165737437280526097921071186376896614672255383499147868774644482938634962894269099899001 : Rat) / 5184128516787476162217886167792171022990230894011235152292047054129310476204951710070619220274448085320903473776916601)
def q11EdgeS005G017082P05LogP6 : Rat := ((23104521779547218345896622228844980698070775290607897024531640798231577904832988196036511980386376536055858036867326548175998801 : Rat) / 1809718021565758981394440542182482601551194114290357885520904361495971685702319198505737662188680032865619945878255121773350828560307587895121)
theorem q11EdgeS005G017082P05LogH6_exact : hsum (q11EdgeS005G017082P05LogY ^ 2) 6 0 = q11EdgeS005G017082P05LogH6 := by
  have hBridge1 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge8 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082P05LogH5_exact : hsum (q11EdgeS005G017082P05LogY ^ 2) 5 1 = q11EdgeS005G017082P05LogH5 := by
  have hBridge1 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge8 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1687651736644955899801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 349088186318192030746521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH6)) = q11EdgeS005G017082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P05LogY ^ 2) 5 0 q11EdgeS005G017082P05LogH6 q11EdgeS005G017082P05LogH5 q11EdgeS005G017082P05LogH6_exact hBridge32
theorem q11EdgeS005G017082P05LogH4_exact : hsum (q11EdgeS005G017082P05LogY ^ 2) 4 2 = q11EdgeS005G017082P05LogH4 := by
  have hBridge1 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge8 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P05LogH4 = N3.frac (428350990569990771256660) (3839970049500112338211731) := by simp only [q11EdgeS005G017082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3839970049500112338211731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1687651736644955899801 : Int) * (1 : Int) * (3839970049500112338211731 : Int) = (1687651736644955899801 : Int) * 349088186318192030746521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH5) = N3.frac (1687651736644955899801) (3839970049500112338211731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3839970049500112338211731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3839970049500112338211731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3839970049500112338211731 + (1687651736644955899801 : Int) * 9) * (3839970049500112338211731 : Int) = (428350990569990771256660 : Int) * 9 * 3839970049500112338211731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH5)) = N3.frac (428350990569990771256660) (3839970049500112338211731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3839970049500112338211731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3839970049500112338211731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (428350990569990771256660 : Int) * 3839970049500112338211731 = (428350990569990771256660 : Int) * 3839970049500112338211731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH5)) = q11EdgeS005G017082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P05LogY ^ 2) 4 1 q11EdgeS005G017082P05LogH5 q11EdgeS005G017082P05LogH4 q11EdgeS005G017082P05LogH5_exact hBridge32
theorem q11EdgeS005G017082P05LogH3_exact : hsum (q11EdgeS005G017082P05LogY ^ 2) 3 3 = q11EdgeS005G017082P05LogH3 := by
  have hBridge1 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge8 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P05LogH3 = N3.frac (1345548531148075515370994164656617675362787110471) (9383417260673206036991678191095336336766627464957) := by simp only [q11EdgeS005G017082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P05LogH4 = N3.frac (428350990569990771256660) (3839970049500112338211731) := by simp only [q11EdgeS005G017082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3839970049500112338211731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1340488180096172290998811170156476619538089637851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1687651736644955899801 : Int) * (428350990569990771256660 : Int) * (1340488180096172290998811170156476619538089637851 : Int) = (722907293129032053168999214305865117813924660 : Int) * 349088186318192030746521 * 3839970049500112338211731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH4) = N3.frac (722907293129032053168999214305865117813924660) (1340488180096172290998811170156476619538089637851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1340488180096172290998811170156476619538089637851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9383417260673206036991678191095336336766627464957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1340488180096172290998811170156476619538089637851 + (722907293129032053168999214305865117813924660 : Int) * 7) * (9383417260673206036991678191095336336766627464957 : Int) = (1345548531148075515370994164656617675362787110471 : Int) * 7 * 1340488180096172290998811170156476619538089637851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH4)) = N3.frac (1345548531148075515370994164656617675362787110471) (9383417260673206036991678191095336336766627464957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9383417260673206036991678191095336336766627464957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9383417260673206036991678191095336336766627464957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1345548531148075515370994164656617675362787110471 : Int) * 9383417260673206036991678191095336336766627464957 = (1345548531148075515370994164656617675362787110471 : Int) * 9383417260673206036991678191095336336766627464957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH4)) = q11EdgeS005G017082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P05LogY ^ 2) 3 2 q11EdgeS005G017082P05LogH4 q11EdgeS005G017082P05LogH3 q11EdgeS005G017082P05LogH4_exact hBridge32
theorem q11EdgeS005G017082P05LogH2_exact : hsum (q11EdgeS005G017082P05LogY ^ 2) 2 4 = q11EdgeS005G017082P05LogH2 := by
  have hBridge1 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge8 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P05LogH2 = N3.frac (3286994199571887823674275838726962970591746281011774375777786337446745952) (16378200564976136138866192345994459677670823372514180523948905972385822985) := by simp only [q11EdgeS005G017082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P05LogH3 = N3.frac (1345548531148075515370994164656617675362787110471) (9383417260673206036991678191095336336766627464957) := by simp only [q11EdgeS005G017082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9383417260673206036991678191095336336766627464957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3275640112995227227773238469198891935534164674502836104789781194477164597 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1687651736644955899801 : Int) * (1345548531148075515370994164656617675362787110471 : Int) * (3275640112995227227773238469198891935534164674502836104789781194477164597 : Int) = (2270817315332119180207473905614207011516321301787654197601028593916271 : Int) * 349088186318192030746521 * 9383417260673206036991678191095336336766627464957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH3) = N3.frac (2270817315332119180207473905614207011516321301787654197601028593916271) (3275640112995227227773238469198891935534164674502836104789781194477164597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3275640112995227227773238469198891935534164674502836104789781194477164597 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16378200564976136138866192345994459677670823372514180523948905972385822985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3275640112995227227773238469198891935534164674502836104789781194477164597 + (2270817315332119180207473905614207011516321301787654197601028593916271 : Int) * 5) * (16378200564976136138866192345994459677670823372514180523948905972385822985 : Int) = (3286994199571887823674275838726962970591746281011774375777786337446745952 : Int) * 5 * 3275640112995227227773238469198891935534164674502836104789781194477164597 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH3)) = N3.frac (3286994199571887823674275838726962970591746281011774375777786337446745952) (16378200564976136138866192345994459677670823372514180523948905972385822985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16378200564976136138866192345994459677670823372514180523948905972385822985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16378200564976136138866192345994459677670823372514180523948905972385822985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3286994199571887823674275838726962970591746281011774375777786337446745952 : Int) * 16378200564976136138866192345994459677670823372514180523948905972385822985 = (3286994199571887823674275838726962970591746281011774375777786337446745952 : Int) * 16378200564976136138866192345994459677670823372514180523948905972385822985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH3)) = q11EdgeS005G017082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P05LogY ^ 2) 2 3 q11EdgeS005G017082P05LogH3 q11EdgeS005G017082P05LogH2 q11EdgeS005G017082P05LogH3_exact hBridge32
theorem q11EdgeS005G017082P05LogH1_exact : hsum (q11EdgeS005G017082P05LogY ^ 2) 1 5 = q11EdgeS005G017082P05LogH1 := by
  have hBridge1 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge8 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P05LogH1 = N3.frac (1911359411596951858493852543644417847421903668641056583181844602525553641400668131004807117883947) (5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185) := by simp only [q11EdgeS005G017082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P05LogH2 = N3.frac (3286994199571887823674275838726962970591746281011774375777786337446745952) (16378200564976136138866192345994459677670823372514180523948905972385822985) := by simp only [q11EdgeS005G017082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16378200564976136138866192345994459677670823372514180523948905972385822985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1687651736644955899801 : Int) * (3286994199571887823674275838726962970591746281011774375777786337446745952 : Int) * (5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 : Int) = (5547301469249393244046708198072493290830099923479072485815541805834439899939662928391614355552 : Int) * 349088186318192030746521 * 16378200564976136138866192345994459677670823372514180523948905972385822985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH2) = N3.frac (5547301469249393244046708198072493290830099923479072485815541805834439899939662928391614355552) (5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 + (5547301469249393244046708198072493290830099923479072485815541805834439899939662928391614355552 : Int) * 3) * (5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 : Int) = (1911359411596951858493852543644417847421903668641056583181844602525553641400668131004807117883947 : Int) * 3 * 5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH2)) = N3.frac (1911359411596951858493852543644417847421903668641056583181844602525553641400668131004807117883947) (5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1911359411596951858493852543644417847421903668641056583181844602525553641400668131004807117883947 : Int) * 5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 = (1911359411596951858493852543644417847421903668641056583181844602525553641400668131004807117883947 : Int) * 5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH2)) = q11EdgeS005G017082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P05LogY ^ 2) 1 4 q11EdgeS005G017082P05LogH2 q11EdgeS005G017082P05LogH1 q11EdgeS005G017082P05LogH2_exact hBridge32
theorem q11EdgeS005G017082P05LogH0_exact : hsum (q11EdgeS005G017082P05LogY ^ 2) 0 6 = q11EdgeS005G017082P05LogH0 := by
  have hBridge1 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge8 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P05LogH0 = N3.frac (1999115187993512599319331373190839143290063051181707198944603919882416415115406191065923797962899302970601119920591285932) (1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385) := by simp only [q11EdgeS005G017082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P05LogH1 = N3.frac (1911359411596951858493852543644417847421903668641056583181844602525553641400668131004807117883947) (5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185) := by simp only [q11EdgeS005G017082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1687651736644955899801 : Int) * (1911359411596951858493852543644417847421903668641056583181844602525553641400668131004807117883947 : Int) * (1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 : Int) = (3225709030334276865445198590853299438824156987381665312165804042631881776499782688735398157236790122053282516478394547 : Int) * 349088186318192030746521 * 5717436330383107395749417506339036062393220706152732532088087182159157604502185404229246510585185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH1) = N3.frac (3225709030334276865445198590853299438824156987381665312165804042631881776499782688735398157236790122053282516478394547) (1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 + (3225709030334276865445198590853299438824156987381665312165804042631881776499782688735398157236790122053282516478394547 : Int) * 1) * (1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 : Int) = (1999115187993512599319331373190839143290063051181707198944603919882416415115406191065923797962899302970601119920591285932 : Int) * 1 * 1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH1)) = N3.frac (1999115187993512599319331373190839143290063051181707198944603919882416415115406191065923797962899302970601119920591285932) (1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1999115187993512599319331373190839143290063051181707198944603919882416415115406191065923797962899302970601119920591285932 : Int) * 1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 = (1999115187993512599319331373190839143290063051181707198944603919882416415115406191065923797962899302970601119920591285932 : Int) * 1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P05LogY ^ 2) * q11EdgeS005G017082P05LogH1)) = q11EdgeS005G017082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P05LogY ^ 2) 0 5 q11EdgeS005G017082P05LogH1 q11EdgeS005G017082P05LogH0 q11EdgeS005G017082P05LogH1_exact hBridge32
theorem q11EdgeS005G017082P05LogP0_exact : (q11EdgeS005G017082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P05LogP0 := by
  have hBridge1 : q11EdgeS005G017082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082P05LogP1_exact : (q11EdgeS005G017082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P05LogP1 := by
  have hBridge1 : q11EdgeS005G017082P05LogP1 = N3.frac (1687651736644955899801) (349088186318192030746521) := by simp only [q11EdgeS005G017082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge10 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1687651736644955899801 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 1 * 349088186318192030746521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P05LogP0 * (q11EdgeS005G017082P05LogY ^ 2)) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1687651736644955899801 : Int) * 349088186318192030746521 = (1687651736644955899801 : Int) * 349088186318192030746521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P05LogP0 * (q11EdgeS005G017082P05LogY ^ 2)) = q11EdgeS005G017082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P05LogY ^ 2) 0 q11EdgeS005G017082P05LogP0 q11EdgeS005G017082P05LogP1 q11EdgeS005G017082P05LogP0_exact hBridge19
theorem q11EdgeS005G017082P05LogP2_exact : (q11EdgeS005G017082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P05LogP2 := by
  have hBridge1 : q11EdgeS005G017082P05LogP2 = N3.frac (2848168384200735584301167521760117551839601) (121862561826924753727164651832406965412553603441) := by simp only [q11EdgeS005G017082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P05LogP1 = N3.frac (1687651736644955899801) (349088186318192030746521) := by simp only [q11EdgeS005G017082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge10 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge9.trans hBridge8
  have hInt11 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (121862561826924753727164651832406965412553603441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1687651736644955899801 : Int) * (1687651736644955899801 : Int) * (121862561826924753727164651832406965412553603441 : Int) = (2848168384200735584301167521760117551839601 : Int) * 349088186318192030746521 * 349088186318192030746521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P05LogP1 * (q11EdgeS005G017082P05LogY ^ 2)) = N3.frac (2848168384200735584301167521760117551839601) (121862561826924753727164651832406965412553603441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121862561826924753727164651832406965412553603441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (121862561826924753727164651832406965412553603441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2848168384200735584301167521760117551839601 : Int) * 121862561826924753727164651832406965412553603441 = (2848168384200735584301167521760117551839601 : Int) * 121862561826924753727164651832406965412553603441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P05LogP1 * (q11EdgeS005G017082P05LogY ^ 2)) = q11EdgeS005G017082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P05LogY ^ 2) 1 q11EdgeS005G017082P05LogP1 q11EdgeS005G017082P05LogP2 q11EdgeS005G017082P05LogP1_exact hBridge19
theorem q11EdgeS005G017082P05LogP3_exact : (q11EdgeS005G017082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P05LogP3 := by
  have hBridge1 : q11EdgeS005G017082P05LogP3 = N3.frac (4806716319853629384339785405904319150697806484119579125779819401) (42540780688249704256795304794790804357586554214322546815451703824378761) := by simp only [q11EdgeS005G017082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P05LogP2 = N3.frac (2848168384200735584301167521760117551839601) (121862561826924753727164651832406965412553603441) := by simp only [q11EdgeS005G017082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge10 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge9.trans hBridge8
  have hInt11 : (121862561826924753727164651832406965412553603441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42540780688249704256795304794790804357586554214322546815451703824378761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2848168384200735584301167521760117551839601 : Int) * (1687651736644955899801 : Int) * (42540780688249704256795304794790804357586554214322546815451703824378761 : Int) = (4806716319853629384339785405904319150697806484119579125779819401 : Int) * 121862561826924753727164651832406965412553603441 * 349088186318192030746521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P05LogP2 * (q11EdgeS005G017082P05LogY ^ 2)) = N3.frac (4806716319853629384339785405904319150697806484119579125779819401) (42540780688249704256795304794790804357586554214322546815451703824378761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42540780688249704256795304794790804357586554214322546815451703824378761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42540780688249704256795304794790804357586554214322546815451703824378761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4806716319853629384339785405904319150697806484119579125779819401 : Int) * 42540780688249704256795304794790804357586554214322546815451703824378761 = (4806716319853629384339785405904319150697806484119579125779819401 : Int) * 42540780688249704256795304794790804357586554214322546815451703824378761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P05LogP2 * (q11EdgeS005G017082P05LogY ^ 2)) = q11EdgeS005G017082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P05LogY ^ 2) 2 q11EdgeS005G017082P05LogP2 q11EdgeS005G017082P05LogP3 q11EdgeS005G017082P05LogP2_exact hBridge19
theorem q11EdgeS005G017082P05LogP4_exact : (q11EdgeS005G017082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P05LogP4 := by
  have hBridge1 : q11EdgeS005G017082P05LogP4 = N3.frac (8112063144760628945540998914334328819361466900267044041213989938212870513579231839201) (14850483975021058170777707808672820941281092743253850732696330343270539232473208842153887040481) := by simp only [q11EdgeS005G017082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P05LogP3 = N3.frac (4806716319853629384339785405904319150697806484119579125779819401) (42540780688249704256795304794790804357586554214322546815451703824378761) := by simp only [q11EdgeS005G017082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge10 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge9.trans hBridge8
  have hInt11 : (42540780688249704256795304794790804357586554214322546815451703824378761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14850483975021058170777707808672820941281092743253850732696330343270539232473208842153887040481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4806716319853629384339785405904319150697806484119579125779819401 : Int) * (1687651736644955899801 : Int) * (14850483975021058170777707808672820941281092743253850732696330343270539232473208842153887040481 : Int) = (8112063144760628945540998914334328819361466900267044041213989938212870513579231839201 : Int) * 42540780688249704256795304794790804357586554214322546815451703824378761 * 349088186318192030746521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P05LogP3 * (q11EdgeS005G017082P05LogY ^ 2)) = N3.frac (8112063144760628945540998914334328819361466900267044041213989938212870513579231839201) (14850483975021058170777707808672820941281092743253850732696330343270539232473208842153887040481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14850483975021058170777707808672820941281092743253850732696330343270539232473208842153887040481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14850483975021058170777707808672820941281092743253850732696330343270539232473208842153887040481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8112063144760628945540998914334328819361466900267044041213989938212870513579231839201 : Int) * 14850483975021058170777707808672820941281092743253850732696330343270539232473208842153887040481 = (8112063144760628945540998914334328819361466900267044041213989938212870513579231839201 : Int) * 14850483975021058170777707808672820941281092743253850732696330343270539232473208842153887040481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P05LogP3 * (q11EdgeS005G017082P05LogY ^ 2)) = q11EdgeS005G017082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P05LogY ^ 2) 3 q11EdgeS005G017082P05LogP3 q11EdgeS005G017082P05LogP4 q11EdgeS005G017082P05LogP3_exact hBridge19
theorem q11EdgeS005G017082P05LogP5_exact : (q11EdgeS005G017082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P05LogP5 := by
  have hBridge1 : q11EdgeS005G017082P05LogP5 = N3.frac (13690337454028817729165737437280526097921071186376896614672255383499147868774644482938634962894269099899001) (5184128516787476162217886167792171022990230894011235152292047054129310476204951710070619220274448085320903473776916601) := by simp only [q11EdgeS005G017082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P05LogP4 = N3.frac (8112063144760628945540998914334328819361466900267044041213989938212870513579231839201) (14850483975021058170777707808672820941281092743253850732696330343270539232473208842153887040481) := by simp only [q11EdgeS005G017082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge10 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge9.trans hBridge8
  have hInt11 : (14850483975021058170777707808672820941281092743253850732696330343270539232473208842153887040481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5184128516787476162217886167792171022990230894011235152292047054129310476204951710070619220274448085320903473776916601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8112063144760628945540998914334328819361466900267044041213989938212870513579231839201 : Int) * (1687651736644955899801 : Int) * (5184128516787476162217886167792171022990230894011235152292047054129310476204951710070619220274448085320903473776916601 : Int) = (13690337454028817729165737437280526097921071186376896614672255383499147868774644482938634962894269099899001 : Int) * 14850483975021058170777707808672820941281092743253850732696330343270539232473208842153887040481 * 349088186318192030746521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P05LogP4 * (q11EdgeS005G017082P05LogY ^ 2)) = N3.frac (13690337454028817729165737437280526097921071186376896614672255383499147868774644482938634962894269099899001) (5184128516787476162217886167792171022990230894011235152292047054129310476204951710070619220274448085320903473776916601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5184128516787476162217886167792171022990230894011235152292047054129310476204951710070619220274448085320903473776916601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5184128516787476162217886167792171022990230894011235152292047054129310476204951710070619220274448085320903473776916601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13690337454028817729165737437280526097921071186376896614672255383499147868774644482938634962894269099899001 : Int) * 5184128516787476162217886167792171022990230894011235152292047054129310476204951710070619220274448085320903473776916601 = (13690337454028817729165737437280526097921071186376896614672255383499147868774644482938634962894269099899001 : Int) * 5184128516787476162217886167792171022990230894011235152292047054129310476204951710070619220274448085320903473776916601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P05LogP4 * (q11EdgeS005G017082P05LogY ^ 2)) = q11EdgeS005G017082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P05LogY ^ 2) 4 q11EdgeS005G017082P05LogP4 q11EdgeS005G017082P05LogP5 q11EdgeS005G017082P05LogP4_exact hBridge19
theorem q11EdgeS005G017082P05LogP6_exact : (q11EdgeS005G017082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P05LogP6 := by
  have hBridge1 : q11EdgeS005G017082P05LogP6 = N3.frac (23104521779547218345896622228844980698070775290607897024531640798231577904832988196036511980386376536055858036867326548175998801) (1809718021565758981394440542182482601551194114290357885520904361495971685702319198505737662188680032865619945878255121773350828560307587895121) := by simp only [q11EdgeS005G017082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P05LogP5 = N3.frac (13690337454028817729165737437280526097921071186376896614672255383499147868774644482938634962894269099899001) (5184128516787476162217886167792171022990230894011235152292047054129310476204951710070619220274448085320903473776916601) := by simp only [q11EdgeS005G017082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge10 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge9.trans hBridge8
  have hInt11 : (5184128516787476162217886167792171022990230894011235152292047054129310476204951710070619220274448085320903473776916601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1809718021565758981394440542182482601551194114290357885520904361495971685702319198505737662188680032865619945878255121773350828560307587895121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13690337454028817729165737437280526097921071186376896614672255383499147868774644482938634962894269099899001 : Int) * (1687651736644955899801 : Int) * (1809718021565758981394440542182482601551194114290357885520904361495971685702319198505737662188680032865619945878255121773350828560307587895121 : Int) = (23104521779547218345896622228844980698070775290607897024531640798231577904832988196036511980386376536055858036867326548175998801 : Int) * 5184128516787476162217886167792171022990230894011235152292047054129310476204951710070619220274448085320903473776916601 * 349088186318192030746521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P05LogP5 * (q11EdgeS005G017082P05LogY ^ 2)) = N3.frac (23104521779547218345896622228844980698070775290607897024531640798231577904832988196036511980386376536055858036867326548175998801) (1809718021565758981394440542182482601551194114290357885520904361495971685702319198505737662188680032865619945878255121773350828560307587895121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1809718021565758981394440542182482601551194114290357885520904361495971685702319198505737662188680032865619945878255121773350828560307587895121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1809718021565758981394440542182482601551194114290357885520904361495971685702319198505737662188680032865619945878255121773350828560307587895121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23104521779547218345896622228844980698070775290607897024531640798231577904832988196036511980386376536055858036867326548175998801 : Int) * 1809718021565758981394440542182482601551194114290357885520904361495971685702319198505737662188680032865619945878255121773350828560307587895121 = (23104521779547218345896622228844980698070775290607897024531640798231577904832988196036511980386376536055858036867326548175998801 : Int) * 1809718021565758981394440542182482601551194114290357885520904361495971685702319198505737662188680032865619945878255121773350828560307587895121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P05LogP5 * (q11EdgeS005G017082P05LogY ^ 2)) = q11EdgeS005G017082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P05LogY ^ 2) 5 q11EdgeS005G017082P05LogP5 q11EdgeS005G017082P05LogP6 q11EdgeS005G017082P05LogP5_exact hBridge19
def q11EdgeS005G017082P05LogPositive : QI := ⟨((38286441235 : Rat) / 274877906944), ((76572882471 : Rat) / 549755813888)⟩
theorem q11EdgeS005G017082P05LogPositive_exact : logPos q11EdgeS005G017082P05LogArgument q11EdgeS005G017082P05LogK = q11EdgeS005G017082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082P05LogArgument q11EdgeS005G017082P05LogK q11EdgeS005G017082P05LogDown q11EdgeS005G017082P05LogUp q11EdgeS005G017082P05LogY q11EdgeS005G017082P05LogH0 q11EdgeS005G017082P05LogP6 q11EdgeS005G017082P05LogPositive
    q11EdgeS005G017082P05LogDown_exact q11EdgeS005G017082P05LogUp_exact q11EdgeS005G017082P05LogY_exact q11EdgeS005G017082P05LogH0_exact q11EdgeS005G017082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P05LogDown = N3.frac (315958945595) (274877906944) := by simp only [q11EdgeS005G017082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P05LogUp = N3.frac (1263835782381) (1099511627776) := by simp only [q11EdgeS005G017082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P05LogY = N3.frac (41081038651) (590836852539) := by simp only [q11EdgeS005G017082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082P05LogH0 = N3.frac (1999115187993512599319331373190839143290063051181707198944603919882416415115406191065923797962899302970601119920591285932) (1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385) := by simp only [q11EdgeS005G017082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P05LogP6 = N3.frac (23104521779547218345896622228844980698070775290607897024531640798231577904832988196036511980386376536055858036867326548175998801) (1809718021565758981394440542182482601551194114290357885520904361495971685702319198505737662188680032865619945878255121773350828560307587895121) := by simp only [q11EdgeS005G017082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (315958945595 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (590836852539 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 590836852539 ≤ (41081038651 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G017082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41081038651 : Int) * (1999115187993512599319331373190839143290063051181707198944603919882416415115406191065923797962899302970601119920591285932 : Int) * (1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515 : Int) = (82125728305762622229892928433529768044622807509822704664008220040575656124632862360743906433134581329356223724161696668146284557732 : Int) * 590836852539 * 1995889478963178322453886174599985843851238894194325533632438115839784533338906408377188399805662512848547837404112891385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogH0) = N3.frac (82125728305762622229892928433529768044622807509822704664008220040575656124632862360743906433134581329356223724161696668146284557732) (1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (82125728305762622229892928433529768044622807509822704664008220040575656124632862360743906433134581329356223724161696668146284557732 : Int) * (1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515 : Int) = (164251456611525244459785856867059536089245615019645409328016440081151312249265724721487812866269162658712447448323393336292569115464 : Int) * 1 * 1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogH0)) = N3.frac (164251456611525244459785856867059536089245615019645409328016440081151312249265724721487812866269162658712447448323393336292569115464) (1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1809718021565758981394440542182482601551194114290357885520904361495971685702319198505737662188680032865619945878255121773350828560307587895121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1069248099845019161181761911215874682081635969564336894637050413435117372307820422937843192259991740573277965565687782229822771673999923977672387674562219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41081038651 : Int) * (23104521779547218345896622228844980698070775290607897024531640798231577904832988196036511980386376536055858036867326548175998801 : Int) * (1069248099845019161181761911215874682081635969564336894637050413435117372307820422937843192259991740573277965565687782229822771673999923977672387674562219 : Int) = (949157752238450578147315425033526419144794480846998774950612230804599944357161587781202713673477288391550199107515624884656620294410657451 : Int) * 590836852539 * 1809718021565758981394440542182482601551194114290357885520904361495971685702319198505737662188680032865619945878255121773350828560307587895121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogP6) = N3.frac (949157752238450578147315425033526419144794480846998774950612230804599944357161587781202713673477288391550199107515624884656620294410657451) (1069248099845019161181761911215874682081635969564336894637050413435117372307820422937843192259991740573277965565687782229822771673999923977672387674562219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (590836852539 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (41081038651 : Int) * (41081038651 : Int) * (349088186318192030746521 : Int) = (1687651736644955899801 : Int) * 590836852539 * 590836852539 := by decide +kernel
  have hBridge36 : (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) = N3.frac (1687651736644955899801) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G017082P05LogY ^ 2) = (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogY) := pow_two q11EdgeS005G017082P05LogY
  have hBridge38 : (q11EdgeS005G017082P05LogY ^ 2) = N3.frac (1687651736644955899801) (349088186318192030746521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 349088186318192030746521 - (1687651736644955899801 : Int) * 1) * (349088186318192030746521 : Int) = (347400534581547074846720 : Int) * 1 * 349088186318192030746521 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G017082P05LogY ^ 2)) = N3.frac (347400534581547074846720) (349088186318192030746521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1069248099845019161181761911215874682081635969564336894637050413435117372307820422937843192259991740573277965565687782229822771673999923977672387674562219 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (349088186318192030746521 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1064078866157566453102280201375508876658038598425477059929137939476843904066308524507041889495863902461163303294111688155643771120328419930404200466350080 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (347400534581547074846720 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (949157752238450578147315425033526419144794480846998774950612230804599944357161587781202713673477288391550199107515624884656620294410657451 : Int) * 349088186318192030746521 * (1064078866157566453102280201375508876658038598425477059929137939476843904066308524507041889495863902461163303294111688155643771120328419930404200466350080 : Int) = (949157752238450578147315425033526419144794480846998774950612230804599944357161587781202713673477288391550199107515624884656620294410657451 : Int) * 1069248099845019161181761911215874682081635969564336894637050413435117372307820422937843192259991740573277965565687782229822771673999923977672387674562219 * (347400534581547074846720 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogP6) / ((1 : Rat) - (q11EdgeS005G017082P05LogY ^ 2))) = N3.frac (949157752238450578147315425033526419144794480846998774950612230804599944357161587781202713673477288391550199107515624884656620294410657451) (1064078866157566453102280201375508876658038598425477059929137939476843904066308524507041889495863902461163303294111688155643771120328419930404200466350080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1064078866157566453102280201375508876658038598425477059929137939476843904066308524507041889495863902461163303294111688155643771120328419930404200466350080 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (532039433078783226551140100687754438329019299212738529964568969738421952033154262253520944747931951230581651647055844077821885560164209965202100233175040 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (949157752238450578147315425033526419144794480846998774950612230804599944357161587781202713673477288391550199107515624884656620294410657451 : Int) * (532039433078783226551140100687754438329019299212738529964568969738421952033154262253520944747931951230581651647055844077821885560164209965202100233175040 : Int) = (949157752238450578147315425033526419144794480846998774950612230804599944357161587781202713673477288391550199107515624884656620294410657451 : Int) * 1 * 1064078866157566453102280201375508876658038598425477059929137939476843904066308524507041889495863902461163303294111688155643771120328419930404200466350080 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogP6) / ((1 : Rat) - (q11EdgeS005G017082P05LogY ^ 2)))) = N3.frac (949157752238450578147315425033526419144794480846998774950612230804599944357161587781202713673477288391550199107515624884656620294410657451) (532039433078783226551140100687754438329019299212738529964568969738421952033154262253520944747931951230581651647055844077821885560164209965202100233175040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G017082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G017082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G017082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G017082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1263835782381 : Int) * 274877906944 - (315958945595 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G017082P05LogUp - q11EdgeS005G017082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1263835782380 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (315958945595 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1263835782380 : Int) = (1 : Int) * 1099511627776 * (315958945595 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G017082P05LogUp - q11EdgeS005G017082P05LogDown) / q11EdgeS005G017082P05LogDown) = N3.frac (1) (1263835782380) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (532039433078783226551140100687754438329019299212738529964568969738421952033154262253520944747931951230581651647055844077821885560164209965202100233175040 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (13655678782355436148145929250985697250444828679793622269090603556619496768850959397840370915196920081584929058941099997997428396044214722440187239318159360 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((164251456611525244459785856867059536089245615019645409328016440081151312249265724721487812866269162658712447448323393336292569115464 : Int) * 532039433078783226551140100687754438329019299212738529964568969738421952033154262253520944747931951230581651647055844077821885560164209965202100233175040 - (949157752238450578147315425033526419144794480846998774950612230804599944357161587781202713673477288391550199107515624884656620294410657451 : Int) * 1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515) * (13655678782355436148145929250985697250444828679793622269090603556619496768850959397840370915196920081584929058941099997997428396044214722440187239318159360 : Int) = (1902034794421364125336212617638423571031002780753844495964750923919622839269529422317266413926012103483219372307137752780100213594312175164162492585848027 : Int) * 1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515 * 532039433078783226551140100687754438329019299212738529964568969738421952033154262253520944747931951230581651647055844077821885560164209965202100233175040 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogP6) / ((1 : Rat) - (q11EdgeS005G017082P05LogY ^ 2))))) = N3.frac (1902034794421364125336212617638423571031002780753844495964750923919622839269529422317266413926012103483219372307137752780100213594312175164162492585848027) (13655678782355436148145929250985697250444828679793622269090603556619496768850959397840370915196920081584929058941099997997428396044214722440187239318159360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G017082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (13655678782355436148145929250985697250444828679793622269090603556619496768850959397840370915196920081584929058941099997997428396044214722440187239318159360 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (13655678782355436148145929250985697250444828679793622269090603556619496768850959397840370915196920081584929058941099997997428396044214722440187239318159360 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1902034794421364125336212617638423571031002780753844495964750923919622839269529422317266413926012103483219372307137752780100213594312175164162492585848027 : Int) * 1 + (0 : Int) * 13655678782355436148145929250985697250444828679793622269090603556619496768850959397840370915196920081584929058941099997997428396044214722440187239318159360) * (13655678782355436148145929250985697250444828679793622269090603556619496768850959397840370915196920081584929058941099997997428396044214722440187239318159360 : Int) = (1902034794421364125336212617638423571031002780753844495964750923919622839269529422317266413926012103483219372307137752780100213594312175164162492585848027 : Int) * 13655678782355436148145929250985697250444828679793622269090603556619496768850959397840370915196920081584929058941099997997428396044214722440187239318159360 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogP6) / ((1 : Rat) - (q11EdgeS005G017082P05LogY ^ 2))))) + ((q11EdgeS005G017082P05LogK : Rat) * L2.lo)) = N3.frac (1902034794421364125336212617638423571031002780753844495964750923919622839269529422317266413926012103483219372307137752780100213594312175164162492585848027) (13655678782355436148145929250985697250444828679793622269090603556619496768850959397840370915196920081584929058941099997997428396044214722440187239318159360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (532039433078783226551140100687754438329019299212738529964568969738421952033154262253520944747931951230581651647055844077821885560164209965202100233175040 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8193407269413261688887557550591418350266897207876173361454362133971698061310575638704222549118152048950957435364659998798457037626528833464112343590895616 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((164251456611525244459785856867059536089245615019645409328016440081151312249265724721487812866269162658712447448323393336292569115464 : Int) * 532039433078783226551140100687754438329019299212738529964568969738421952033154262253520944747931951230581651647055844077821885560164209965202100233175040 + (949157752238450578147315425033526419144794480846998774950612230804599944357161587781202713673477288391550199107515624884656620294410657451 : Int) * 1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515) * (8193407269413261688887557550591418350266897207876173361454362133971698061310575638704222549118152048950957435364659998798457037626528833464112343590895616 : Int) = (1141220876652847709260496514860861079933692701066016357248860641914042182418426435068646048932510923133512766484765111414192639637833752522402563399758307 : Int) * 1179245057766308933114448138369622643335021914381554138525351324075473774473892374917874976867399598361097651448621196959348168476515 * 532039433078783226551140100687754438329019299212738529964568969738421952033154262253520944747931951230581651647055844077821885560164209965202100233175040 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogP6) / ((1 : Rat) - (q11EdgeS005G017082P05LogY ^ 2))))) = N3.frac (1141220876652847709260496514860861079933692701066016357248860641914042182418426435068646048932510923133512766484765111414192639637833752522402563399758307) (8193407269413261688887557550591418350266897207876173361454362133971698061310575638704222549118152048950957435364659998798457037626528833464112343590895616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8193407269413261688887557550591418350266897207876173361454362133971698061310575638704222549118152048950957435364659998798457037626528833464112343590895616 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1263835782380 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (40967036347066308444437787752957091751334486039380866807271810669858490306552878193521112745590760244754787176823299993992285188132644167320561717954478080 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1141220876652847709260496514860861079933692701066016357248860641914042182418426435068646048932510923133512766484765111414192639637833752522402563399758307 : Int) * 1263835782380 + (1 : Int) * 8193407269413261688887557550591418350266897207876173361454362133971698061310575638704222549118152048950957435364659998798457037626528833464112343590895616) * (40967036347066308444437787752957091751334486039380866807271810669858490306552878193521112745590760244754787176823299993992285188132644167320561717954478080 : Int) = (5706104383296653387627768511445804319216531422213185731804060566950177872756544702044484947741569295420922154366382034585422302606658522772551249440733551 : Int) * 8193407269413261688887557550591418350266897207876173361454362133971698061310575638704222549118152048950957435364659998798457037626528833464112343590895616 * 1263835782380 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogP6) / ((1 : Rat) - (q11EdgeS005G017082P05LogY ^ 2))))) + ((q11EdgeS005G017082P05LogUp - q11EdgeS005G017082P05LogDown) / q11EdgeS005G017082P05LogDown)) = N3.frac (5706104383296653387627768511445804319216531422213185731804060566950177872756544702044484947741569295420922154366382034585422302606658522772551249440733551) (40967036347066308444437787752957091751334486039380866807271810669858490306552878193521112745590760244754787176823299993992285188132644167320561717954478080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G017082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (40967036347066308444437787752957091751334486039380866807271810669858490306552878193521112745590760244754787176823299993992285188132644167320561717954478080 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (40967036347066308444437787752957091751334486039380866807271810669858490306552878193521112745590760244754787176823299993992285188132644167320561717954478080 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((5706104383296653387627768511445804319216531422213185731804060566950177872756544702044484947741569295420922154366382034585422302606658522772551249440733551 : Int) * 1 + (0 : Int) * 40967036347066308444437787752957091751334486039380866807271810669858490306552878193521112745590760244754787176823299993992285188132644167320561717954478080) * (40967036347066308444437787752957091751334486039380866807271810669858490306552878193521112745590760244754787176823299993992285188132644167320561717954478080 : Int) = (5706104383296653387627768511445804319216531422213185731804060566950177872756544702044484947741569295420922154366382034585422302606658522772551249440733551 : Int) * 40967036347066308444437787752957091751334486039380866807271810669858490306552878193521112745590760244754787176823299993992285188132644167320561717954478080 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogP6) / ((1 : Rat) - (q11EdgeS005G017082P05LogY ^ 2))))) + ((q11EdgeS005G017082P05LogUp - q11EdgeS005G017082P05LogDown) / q11EdgeS005G017082P05LogDown)) + ((q11EdgeS005G017082P05LogK : Rat) * L2.hi)) = N3.frac (5706104383296653387627768511445804319216531422213185731804060566950177872756544702044484947741569295420922154366382034585422302606658522772551249440733551) (40967036347066308444437787752957091751334486039380866807271810669858490306552878193521112745590760244754787176823299993992285188132644167320561717954478080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13655678782355436148145929250985697250444828679793622269090603556619496768850959397840370915196920081584929058941099997997428396044214722440187239318159360 : Nat) := by decide +kernel
  have hInt113 : (153145764940 : Int) * 13655678782355436148145929250985697250444828679793622269090603556619496768850959397840370915196920081584929058941099997997428396044214722440187239318159360 ≤ (1902034794421364125336212617638423571031002780753844495964750923919622839269529422317266413926012103483219372307137752780100213594312175164162492585848027 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1902034794421364125336212617638423571031002780753844495964750923919622839269529422317266413926012103483219372307137752780100213594312175164162492585848027 : Int) * 1099511627776 < ((153145764940 : Int)+1) * 13655678782355436148145929250985697250444828679793622269090603556619496768850959397840370915196920081584929058941099997997428396044214722440187239318159360 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogP6) / ((1 : Rat) - (q11EdgeS005G017082P05LogY ^ 2))))) + ((q11EdgeS005G017082P05LogK : Rat) * L2.lo))) = N3.frac (153145764940) 1099511627776 := root129_rdn_cert (153145764940 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (40967036347066308444437787752957091751334486039380866807271810669858490306552878193521112745590760244754787176823299993992285188132644167320561717954478080 : Nat) := by decide +kernel
  have hInt117 : ((153145764942 : Int)-1) * 40967036347066308444437787752957091751334486039380866807271810669858490306552878193521112745590760244754787176823299993992285188132644167320561717954478080 < (5706104383296653387627768511445804319216531422213185731804060566950177872756544702044484947741569295420922154366382034585422302606658522772551249440733551 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (5706104383296653387627768511445804319216531422213185731804060566950177872756544702044484947741569295420922154366382034585422302606658522772551249440733551 : Int) * 1099511627776 ≤ (153145764942 : Int) * 40967036347066308444437787752957091751334486039380866807271810669858490306552878193521112745590760244754787176823299993992285188132644167320561717954478080 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogP6) / ((1 : Rat) - (q11EdgeS005G017082P05LogY ^ 2))))) + ((q11EdgeS005G017082P05LogUp - q11EdgeS005G017082P05LogDown) / q11EdgeS005G017082P05LogDown)) + ((q11EdgeS005G017082P05LogK : Rat) * L2.hi))) = N3.frac (153145764942) 1099511627776 := root129_rup_cert (153145764942 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G017082P05LogPositive.lo = N3.frac (38286441235) (274877906944) := by simp only [q11EdgeS005G017082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G017082P05LogPositive.hi = N3.frac (76572882471) (549755813888) := by simp only [q11EdgeS005G017082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (153145764940 : Int) * 274877906944 = (38286441235 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogP6) / ((1 : Rat) - (q11EdgeS005G017082P05LogY ^ 2))))) + ((q11EdgeS005G017082P05LogK : Rat) * L2.lo))) = q11EdgeS005G017082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (153145764942 : Int) * 549755813888 = (76572882471 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P05LogY * q11EdgeS005G017082P05LogP6) / ((1 : Rat) - (q11EdgeS005G017082P05LogY ^ 2))))) + ((q11EdgeS005G017082P05LogUp - q11EdgeS005G017082P05LogDown) / q11EdgeS005G017082P05LogDown)) + ((q11EdgeS005G017082P05LogK : Rat) * L2.hi))) = q11EdgeS005G017082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G017082P05LogValue : QI := ⟨((38286441235 : Rat) / 274877906944), ((76572882471 : Rat) / 549755813888)⟩
theorem q11EdgeS005G017082P05LogValue_exact : logI q11EdgeS005G017082P05LogArgument = q11EdgeS005G017082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082P05LogArgument q11EdgeS005G017082P05LogK q11EdgeS005G017082P05LogPositive q11EdgeS005G017082P05LogValue q11EdgeS005G017082P05LogK_exact q11EdgeS005G017082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P05LogArgument = N3.frac (5928869291985990924214275051819623418586409) (5157996645597403915744849050722061006250000) := by simp only [q11EdgeS005G017082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (5157996645597403915744849050722061006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 5157996645597403915744849050722061006250000 < (5928869291985990924214275051819623418586409 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P05LogPositive.lo = N3.frac (38286441235) (274877906944) := by simp only [q11EdgeS005G017082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082P05LogPositive.hi = N3.frac (76572882471) (549755813888) := by simp only [q11EdgeS005G017082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082P05LogValue.lo = N3.frac (38286441235) (274877906944) := by simp only [q11EdgeS005G017082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082P05LogValue.hi = N3.frac (76572882471) (549755813888) := by simp only [q11EdgeS005G017082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (38286441235 : Int) * 274877906944 = (38286441235 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082P05LogPositive.lo = q11EdgeS005G017082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (76572882471 : Int) * 549755813888 = (76572882471 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082P05LogPositive.hi = q11EdgeS005G017082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082P05AtanMagnitude : Rat := ((730479614470341639347 : Rat) / 2322771797837500000000)
def q11EdgeS005G017082P05AtanReduced : Rat := ((730479614470341639347 : Rat) / 2322771797837500000000)
def q11EdgeS005G017082P05AtanRatio : Rat := ((35243921179050973964 : Rat) / 589503929754137743491)
def q11EdgeS005G017082P05AtanDown : Rat := ((65735102327 : Rat) / 1099511627776)
def q11EdgeS005G017082P05AtanUp : Rat := ((8216887791 : Rat) / 137438953472)
def q11EdgeS005G017082P05AtanIndex : Nat := 1
theorem q11EdgeS005G017082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082P05AtanArgument = q11EdgeS005G017082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082P05AtanArgument = N3.frac (-730479614470341639347) (2322771797837500000000) := by simp only [q11EdgeS005G017082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2322771797837500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-730479614470341639347 : Int) * 1 < (0 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G017082P05AtanArgument) = N3.frac (730479614470341639347) (2322771797837500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-730479614470341639347) (2322771797837500000000))
  have hBridge8 : q11EdgeS005G017082P05AtanMagnitude = N3.frac (730479614470341639347) (2322771797837500000000) := by simp only [q11EdgeS005G017082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (730479614470341639347 : Int) * 2322771797837500000000 = (730479614470341639347 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G017082P05AtanArgument) = q11EdgeS005G017082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G017082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082P05AtanMagnitude = q11EdgeS005G017082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G017082P05AtanMagnitude = N3.frac (730479614470341639347) (2322771797837500000000) := by simp only [q11EdgeS005G017082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2322771797837500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (730479614470341639347 : Int) * 1 ≤ (1 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082P05AtanReduced = N3.frac (730479614470341639347) (2322771797837500000000) := by simp only [q11EdgeS005G017082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (730479614470341639347 : Int) * 2322771797837500000000 = (730479614470341639347 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P05AtanMagnitude = q11EdgeS005G017082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082P05AtanIndex_exact : atIdx q11EdgeS005G017082P05AtanReduced = q11EdgeS005G017082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G017082P05AtanReduced = N3.frac (730479614470341639347) (2322771797837500000000) := by simp only [q11EdgeS005G017082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2322771797837500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2322771797837500000000 ≤ (730479614470341639347 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2322771797837500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (730479614470341639347 : Int) * 8 < (3 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G017082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G017082P05AtanIndex]
theorem q11EdgeS005G017082P05AtanRatio_exact : (q11EdgeS005G017082P05AtanReduced - (q11EdgeS005G017082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082P05AtanReduced * ((q11EdgeS005G017082P05AtanIndex : Rat) / 4)) = q11EdgeS005G017082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G017082P05AtanReduced = N3.frac (730479614470341639347) (2322771797837500000000) := by simp only [q11EdgeS005G017082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G017082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G017082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G017082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((730479614470341639347 : Int) * 4 - (1 : Int) * 2322771797837500000000) * (2322771797837500000000 : Int) = (149786665010966639347 : Int) * 2322771797837500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082P05AtanReduced - ((q11EdgeS005G017082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (149786665010966639347) (2322771797837500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (730479614470341639347 : Int) * (1 : Int) * (9291087191350000000000 : Int) = (730479614470341639347 : Int) * 2322771797837500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P05AtanReduced * ((q11EdgeS005G017082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (730479614470341639347) (9291087191350000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9291087191350000000000 + (730479614470341639347 : Int) * 1) * (9291087191350000000000 : Int) = (10021566805820341639347 : Int) * 1 * 9291087191350000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082P05AtanReduced * ((q11EdgeS005G017082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10021566805820341639347) (9291087191350000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (589503929754137743491 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10021566805820341639347 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (149786665010966639347 : Int) * 9291087191350000000000 * (589503929754137743491 : Int) = (35243921179050973964 : Int) * 2322771797837500000000 * (10021566805820341639347 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082P05AtanReduced - ((q11EdgeS005G017082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P05AtanReduced * ((q11EdgeS005G017082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (35243921179050973964) (589503929754137743491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082P05AtanRatio = N3.frac (35243921179050973964) (589503929754137743491) := by simp only [q11EdgeS005G017082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (589503929754137743491 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (589503929754137743491 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (35243921179050973964 : Int) * 589503929754137743491 = (35243921179050973964 : Int) * 589503929754137743491 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082P05AtanReduced - ((q11EdgeS005G017082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P05AtanReduced * ((q11EdgeS005G017082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082P05AtanDown_exact : rdn q11EdgeS005G017082P05AtanRatio = q11EdgeS005G017082P05AtanDown := by
  have hBridge1 : q11EdgeS005G017082P05AtanRatio = N3.frac (35243921179050973964) (589503929754137743491) := by simp only [q11EdgeS005G017082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (589503929754137743491 : Nat) := by decide +kernel
  have hInt3 : (65735102327 : Int) * 589503929754137743491 ≤ (35243921179050973964 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (35243921179050973964 : Int) * 1099511627776 < ((65735102327 : Int)+1) * 589503929754137743491 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082P05AtanRatio) = N3.frac (65735102327) 1099511627776 := root129_rdn_cert (65735102327 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (65735102327 : Int) * 1099511627776 = (65735102327 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082P05AtanRatio) = q11EdgeS005G017082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082P05AtanUp_exact : rup q11EdgeS005G017082P05AtanRatio = q11EdgeS005G017082P05AtanUp := by
  have hBridge1 : q11EdgeS005G017082P05AtanRatio = N3.frac (35243921179050973964) (589503929754137743491) := by simp only [q11EdgeS005G017082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (589503929754137743491 : Nat) := by decide +kernel
  have hInt3 : ((65735102328 : Int)-1) * 589503929754137743491 < (35243921179050973964 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (35243921179050973964 : Int) * 1099511627776 ≤ (65735102328 : Int) * 589503929754137743491 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082P05AtanRatio) = N3.frac (65735102328) 1099511627776 := root129_rup_cert (65735102328 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P05AtanUp = N3.frac (8216887791) (137438953472) := by simp only [q11EdgeS005G017082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (65735102328 : Int) * 137438953472 = (8216887791 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082P05AtanRatio) = q11EdgeS005G017082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082P05AtanH0 : Rat := ((8936858187990158022680368838094692454002488072319961773740925913056335004164522291546956916746806841209949374103161189045653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G017082P05AtanH1 : Rat := ((2461787629693871477466583715393286399038037662025660952371472668593694714982640714459332758092900603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G017082P05AtanH2 : Rat := ((1221307607526358557327403907805885561479791093864134100546957012828312151413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G017082P05AtanH3 : Rat := ((144287598604767006352308144979666023487050569866399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G017082P05AtanH4 : Rat := ((13259294082659450474433575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G017082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P05AtanP1 : Rat := ((4321103677941160814929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G017082P05AtanP2 : Rat := ((18671936995516627245961820467423819389275041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G017082P05AtanP3 : Rat := ((80683375625612525946167378541577876555921267583061565670079887089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G017082P05AtanP4 : Rat := ((348641231164542492798265863597748106540070547284556458373196062326853762738215545551681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G017082P05AtanP5 : Rat := ((1506514906267039022894003326627274805871745153511218788465999127581316241639224345601238719973713410845845649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G017082P05AtanP6 : Rat := ((6509807102343685462614737452018113231017622094576938910525938900367093532969707461901067276550704933112524257278323651206988893921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G017082P05AtanH6_exact : hsum (-q11EdgeS005G017082P05AtanDown ^ 2) 6 0 = q11EdgeS005G017082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge8 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (-4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082P05AtanH5_exact : hsum (-q11EdgeS005G017082P05AtanDown ^ 2) 5 1 = q11EdgeS005G017082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge8 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (-4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4321103677941160814929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH6)) = q11EdgeS005G017082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P05AtanDown ^ 2) 5 0 q11EdgeS005G017082P05AtanH6 q11EdgeS005G017082P05AtanH5 q11EdgeS005G017082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6cec8e970737e8b9 : q11EdgeS005G017082P05AtanH4 = N3.frac (13259294082659450474433575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanH4_exact : hsum (-q11EdgeS005G017082P05AtanDown ^ 2) 4 2 = q11EdgeS005G017082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge8 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (-4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P05AtanH4 = N3.frac (13259294082659450474433575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6cec8e970737e8b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4321103677941160814929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4321103677941160814929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH5) = N3.frac (-4321103677941160814929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4321103677941160814929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13259294082659450474433575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH5)) = N3.frac (13259294082659450474433575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13259294082659450474433575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13259294082659450474433575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH5)) = q11EdgeS005G017082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P05AtanDown ^ 2) 4 1 q11EdgeS005G017082P05AtanH5 q11EdgeS005G017082P05AtanH4 q11EdgeS005G017082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b50b4ccf510fd143 : q11EdgeS005G017082P05AtanH3 = N3.frac (144287598604767006352308144979666023487050569866399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanH3_exact : hsum (-q11EdgeS005G017082P05AtanDown ^ 2) 3 3 = q11EdgeS005G017082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge8 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (-4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P05AtanH3 = N3.frac (144287598604767006352308144979666023487050569866399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b50b4ccf510fd143
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P05AtanH4 = N3.frac (13259294082659450474433575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6cec8e970737e8b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4321103677941160814929 : Int) * (13259294082659450474433575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-57294784427483221408093351320856494126678841175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH4) = N3.frac (-57294784427483221408093351320856494126678841175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-57294784427483221408093351320856494126678841175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144287598604767006352308144979666023487050569866399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH4)) = N3.frac (144287598604767006352308144979666023487050569866399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144287598604767006352308144979666023487050569866399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144287598604767006352308144979666023487050569866399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH4)) = q11EdgeS005G017082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P05AtanDown ^ 2) 3 2 q11EdgeS005G017082P05AtanH4 q11EdgeS005G017082P05AtanH3 q11EdgeS005G017082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4983eb7f07854a3a : q11EdgeS005G017082P05AtanH2 = N3.frac (1221307607526358557327403907805885561479791093864134100546957012828312151413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanH2_exact : hsum (-q11EdgeS005G017082P05AtanDown ^ 2) 2 4 = q11EdgeS005G017082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge8 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (-4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P05AtanH2 = N3.frac (1221307607526358557327403907805885561479791093864134100546957012828312151413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4983eb7f07854a3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P05AtanH3 = N3.frac (144287598604767006352308144979666023487050569866399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b50b4ccf510fd143
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4321103677941160814929 : Int) * (144287598604767006352308144979666023487050569866399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-623481673012356614764252041791393997731049334133967486263216933494670671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH3) = N3.frac (-623481673012356614764252041791393997731049334133967486263216933494670671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-623481673012356614764252041791393997731049334133967486263216933494670671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221307607526358557327403907805885561479791093864134100546957012828312151413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH3)) = N3.frac (1221307607526358557327403907805885561479791093864134100546957012828312151413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221307607526358557327403907805885561479791093864134100546957012828312151413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221307607526358557327403907805885561479791093864134100546957012828312151413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH3)) = q11EdgeS005G017082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P05AtanDown ^ 2) 2 3 q11EdgeS005G017082P05AtanH3 q11EdgeS005G017082P05AtanH2 q11EdgeS005G017082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_59e2c8d31dcc2aeb : q11EdgeS005G017082P05AtanH1 = N3.frac (2461787629693871477466583715393286399038037662025660952371472668593694714982640714459332758092900603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanH1_exact : hsum (-q11EdgeS005G017082P05AtanDown ^ 2) 1 5 = q11EdgeS005G017082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge8 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (-4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P05AtanH1 = N3.frac (2461787629693871477466583715393286399038037662025660952371472668593694714982640714459332758092900603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59e2c8d31dcc2aeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P05AtanH2 = N3.frac (1221307607526358557327403907805885561479791093864134100546957012828312151413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4983eb7f07854a3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4321103677941160814929 : Int) * (1221307607526358557327403907805885561479791093864134100546957012828312151413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5277396794779667699666355232546293328086061296272996917360388440969068293999120817188452318844677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH2) = N3.frac (-5277396794779667699666355232546293328086061296272996917360388440969068293999120817188452318844677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5277396794779667699666355232546293328086061296272996917360388440969068293999120817188452318844677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461787629693871477466583715393286399038037662025660952371472668593694714982640714459332758092900603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH2)) = N3.frac (2461787629693871477466583715393286399038037662025660952371472668593694714982640714459332758092900603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461787629693871477466583715393286399038037662025660952371472668593694714982640714459332758092900603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461787629693871477466583715393286399038037662025660952371472668593694714982640714459332758092900603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH2)) = q11EdgeS005G017082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P05AtanDown ^ 2) 1 4 q11EdgeS005G017082P05AtanH2 q11EdgeS005G017082P05AtanH1 q11EdgeS005G017082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_89eb917a0b8b386c : q11EdgeS005G017082P05AtanH0 = N3.frac (8936858187990158022680368838094692454002488072319961773740925913056335004164522291546956916746806841209949374103161189045653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanH0_exact : hsum (-q11EdgeS005G017082P05AtanDown ^ 2) 0 6 = q11EdgeS005G017082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge8 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (-4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P05AtanH0 = N3.frac (8936858187990158022680368838094692454002488072319961773740925913056335004164522291546956916746806841209949374103161189045653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89eb917a0b8b386c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P05AtanH1 = N3.frac (2461787629693871477466583715393286399038037662025660952371472668593694714982640714459332758092900603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59e2c8d31dcc2aeb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4321103677941160814929 : Int) * (2461787629693871477466583715393286399038037662025660952371472668593694714982640714459332758092900603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-10637639580980240477391092895743690549942499833297698217308757357009006123832447844764232368870744715455116782408875502187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH1) = N3.frac (-10637639580980240477391092895743690549942499833297698217308757357009006123832447844764232368870744715455116782408875502187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-10637639580980240477391092895743690549942499833297698217308757357009006123832447844764232368870744715455116782408875502187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936858187990158022680368838094692454002488072319961773740925913056335004164522291546956916746806841209949374103161189045653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH1)) = N3.frac (8936858187990158022680368838094692454002488072319961773740925913056335004164522291546956916746806841209949374103161189045653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936858187990158022680368838094692454002488072319961773740925913056335004164522291546956916746806841209949374103161189045653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936858187990158022680368838094692454002488072319961773740925913056335004164522291546956916746806841209949374103161189045653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P05AtanDown ^ 2)) * q11EdgeS005G017082P05AtanH1)) = q11EdgeS005G017082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P05AtanDown ^ 2) 0 5 q11EdgeS005G017082P05AtanH1 q11EdgeS005G017082P05AtanH0 q11EdgeS005G017082P05AtanH1_exact hBridge33
theorem q11EdgeS005G017082P05AtanP0_exact : (q11EdgeS005G017082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G017082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_779dc0285daff2fb : q11EdgeS005G017082P05AtanP1 = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanP1_exact : (q11EdgeS005G017082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G017082P05AtanP1 = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_779dc0285daff2fb
  have hBridge2 : q11EdgeS005G017082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge10 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4321103677941160814929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P05AtanP0 * (q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4321103677941160814929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4321103677941160814929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P05AtanP0 * (q11EdgeS005G017082P05AtanDown ^ 2)) = q11EdgeS005G017082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P05AtanDown ^ 2) 0 q11EdgeS005G017082P05AtanP0 q11EdgeS005G017082P05AtanP1 q11EdgeS005G017082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_086e2d4defc611be : q11EdgeS005G017082P05AtanP2 = N3.frac (18671936995516627245961820467423819389275041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanP2_exact : (q11EdgeS005G017082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G017082P05AtanP2 = N3.frac (18671936995516627245961820467423819389275041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_086e2d4defc611be
  have hBridge2 : q11EdgeS005G017082P05AtanP1 = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_779dc0285daff2fb
  have hBridge3 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge10 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4321103677941160814929 : Int) * (4321103677941160814929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18671936995516627245961820467423819389275041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P05AtanP1 * (q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (18671936995516627245961820467423819389275041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18671936995516627245961820467423819389275041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18671936995516627245961820467423819389275041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P05AtanP1 * (q11EdgeS005G017082P05AtanDown ^ 2)) = q11EdgeS005G017082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P05AtanDown ^ 2) 1 q11EdgeS005G017082P05AtanP1 q11EdgeS005G017082P05AtanP2 q11EdgeS005G017082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7633c42260eac1e2 : q11EdgeS005G017082P05AtanP3 = N3.frac (80683375625612525946167378541577876555921267583061565670079887089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanP3_exact : (q11EdgeS005G017082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G017082P05AtanP3 = N3.frac (80683375625612525946167378541577876555921267583061565670079887089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7633c42260eac1e2
  have hBridge2 : q11EdgeS005G017082P05AtanP2 = N3.frac (18671936995516627245961820467423819389275041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_086e2d4defc611be
  have hBridge3 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge10 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18671936995516627245961820467423819389275041 : Int) * (4321103677941160814929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (80683375625612525946167378541577876555921267583061565670079887089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P05AtanP2 * (q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (80683375625612525946167378541577876555921267583061565670079887089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80683375625612525946167378541577876555921267583061565670079887089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (80683375625612525946167378541577876555921267583061565670079887089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P05AtanP2 * (q11EdgeS005G017082P05AtanDown ^ 2)) = q11EdgeS005G017082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P05AtanDown ^ 2) 2 q11EdgeS005G017082P05AtanP2 q11EdgeS005G017082P05AtanP3 q11EdgeS005G017082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2eebe2ab3b236ecf : q11EdgeS005G017082P05AtanP4 = N3.frac (348641231164542492798265863597748106540070547284556458373196062326853762738215545551681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanP4_exact : (q11EdgeS005G017082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G017082P05AtanP4 = N3.frac (348641231164542492798265863597748106540070547284556458373196062326853762738215545551681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2eebe2ab3b236ecf
  have hBridge2 : q11EdgeS005G017082P05AtanP3 = N3.frac (80683375625612525946167378541577876555921267583061565670079887089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7633c42260eac1e2
  have hBridge3 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge10 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80683375625612525946167378541577876555921267583061565670079887089 : Int) * (4321103677941160814929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (348641231164542492798265863597748106540070547284556458373196062326853762738215545551681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P05AtanP3 * (q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (348641231164542492798265863597748106540070547284556458373196062326853762738215545551681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (348641231164542492798265863597748106540070547284556458373196062326853762738215545551681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (348641231164542492798265863597748106540070547284556458373196062326853762738215545551681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P05AtanP3 * (q11EdgeS005G017082P05AtanDown ^ 2)) = q11EdgeS005G017082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P05AtanDown ^ 2) 3 q11EdgeS005G017082P05AtanP3 q11EdgeS005G017082P05AtanP4 q11EdgeS005G017082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_95cb8d989d9109d1 : q11EdgeS005G017082P05AtanP5 = N3.frac (1506514906267039022894003326627274805871745153511218788465999127581316241639224345601238719973713410845845649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanP5_exact : (q11EdgeS005G017082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G017082P05AtanP5 = N3.frac (1506514906267039022894003326627274805871745153511218788465999127581316241639224345601238719973713410845845649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95cb8d989d9109d1
  have hBridge2 : q11EdgeS005G017082P05AtanP4 = N3.frac (348641231164542492798265863597748106540070547284556458373196062326853762738215545551681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2eebe2ab3b236ecf
  have hBridge3 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge10 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (348641231164542492798265863597748106540070547284556458373196062326853762738215545551681 : Int) * (4321103677941160814929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1506514906267039022894003326627274805871745153511218788465999127581316241639224345601238719973713410845845649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P05AtanP4 * (q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (1506514906267039022894003326627274805871745153511218788465999127581316241639224345601238719973713410845845649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1506514906267039022894003326627274805871745153511218788465999127581316241639224345601238719973713410845845649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1506514906267039022894003326627274805871745153511218788465999127581316241639224345601238719973713410845845649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P05AtanP4 * (q11EdgeS005G017082P05AtanDown ^ 2)) = q11EdgeS005G017082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P05AtanDown ^ 2) 4 q11EdgeS005G017082P05AtanP4 q11EdgeS005G017082P05AtanP5 q11EdgeS005G017082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_663cd46581584f15 : q11EdgeS005G017082P05AtanP6 = N3.frac (6509807102343685462614737452018113231017622094576938910525938900367093532969707461901067276550704933112524257278323651206988893921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanP6_exact : (q11EdgeS005G017082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G017082P05AtanP6 = N3.frac (6509807102343685462614737452018113231017622094576938910525938900367093532969707461901067276550704933112524257278323651206988893921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_663cd46581584f15
  have hBridge2 : q11EdgeS005G017082P05AtanP5 = N3.frac (1506514906267039022894003326627274805871745153511218788465999127581316241639224345601238719973713410845845649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95cb8d989d9109d1
  have hBridge3 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65735102327 : Int) * (65735102327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4321103677941160814929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P05AtanDown ^ 2) = (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanDown) := pow_two q11EdgeS005G017082P05AtanDown
  have hBridge10 : (q11EdgeS005G017082P05AtanDown ^ 2) = N3.frac (4321103677941160814929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1506514906267039022894003326627274805871745153511218788465999127581316241639224345601238719973713410845845649 : Int) * (4321103677941160814929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6509807102343685462614737452018113231017622094576938910525938900367093532969707461901067276550704933112524257278323651206988893921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P05AtanP5 * (q11EdgeS005G017082P05AtanDown ^ 2)) = N3.frac (6509807102343685462614737452018113231017622094576938910525938900367093532969707461901067276550704933112524257278323651206988893921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6509807102343685462614737452018113231017622094576938910525938900367093532969707461901067276550704933112524257278323651206988893921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6509807102343685462614737452018113231017622094576938910525938900367093532969707461901067276550704933112524257278323651206988893921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P05AtanP5 * (q11EdgeS005G017082P05AtanDown ^ 2)) = q11EdgeS005G017082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P05AtanDown ^ 2) 5 q11EdgeS005G017082P05AtanP5 q11EdgeS005G017082P05AtanP6 q11EdgeS005G017082P05AtanP5_exact hBridge19
def q11EdgeS005G017082P05AtanSeries : QI := ⟨((9232625403938471825019398332956882300194748670388782988110303908454569797553161670280417763575563445203943395873441422826333678407682307439154358345295346836273 : Rat) / (45045 * 2 ^ 520)), ((9232625404079093953973635694062597419875730596115215067469380113656897353703389193684160291605503254918670217496884755137522955935746298135234855341836139191503 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G017082P05AtanShifted : QI := ⟨((4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G017082P05AtanPositive : QI := ⟨((4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G017082P05AtanValue : QI := ⟨((-335013838811 : Rat) / 1099511627776), ((-335013838809 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c5ddae7b7ce4e694 : q11EdgeS005G017082P05AtanSeries.lo = N3.frac (9232625403938471825019398332956882300194748670388782988110303908454569797553161670280417763575563445203943395873441422826333678407682307439154358345295346836273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38ca56bd6fe6108e : q11EdgeS005G017082P05AtanSeries.hi = N3.frac (9232625404079093953973635694062597419875730596115215067469380113656897353703389193684160291605503254918670217496884755137522955935746298135234855341836139191503) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanSeries_exact : atser q11EdgeS005G017082P05AtanRatio = q11EdgeS005G017082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082P05AtanRatio q11EdgeS005G017082P05AtanDown q11EdgeS005G017082P05AtanUp q11EdgeS005G017082P05AtanH0 q11EdgeS005G017082P05AtanP6 q11EdgeS005G017082P05AtanSeries
    q11EdgeS005G017082P05AtanDown_exact q11EdgeS005G017082P05AtanUp_exact q11EdgeS005G017082P05AtanH0_exact q11EdgeS005G017082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P05AtanDown = N3.frac (65735102327) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P05AtanUp = N3.frac (8216887791) (137438953472) := by simp only [q11EdgeS005G017082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P05AtanH0 = N3.frac (8936858187990158022680368838094692454002488072319961773740925913056335004164522291546956916746806841209949374103161189045653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89eb917a0b8b386c
  have hBridge7 : q11EdgeS005G017082P05AtanP6 = N3.frac (6509807102343685462614737452018113231017622094576938910525938900367093532969707461901067276550704933112524257278323651206988893921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_663cd46581584f15
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (65735102327 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G017082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (65735102327 : Int) * (8936858187990158022680368838094692454002488072319961773740925913056335004164522291546956916746806841209949374103161189045653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (587465287469420840089794032386256704179448294146549663481588186482484086814346843977911740047811767657439662597160904616090991429534531 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanH0) = N3.frac (587465287469420840089794032386256704179448294146549663481588186482484086814346843977911740047811767657439662597160904616090991429534531) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65735102327 : Int) * (6509807102343685462614737452018113231017622094576938910525938900367093532969707461901067276550704933112524257278323651206988893921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (427922836001593525407282099386649925898415978727231151057850491003380751253343668199322111374571796382135472657460279731115671999449483254167 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanP6) = N3.frac (427922836001593525407282099386649925898415978727231151057850491003380751253343668199322111374571796382135472657460279731115671999449483254167) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (427922836001593525407282099386649925898415978727231151057850491003380751253343668199322111374571796382135472657460279731115671999449483254167 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (427922836001593525407282099386649925898415978727231151057850491003380751253343668199322111374571796382135472657460279731115671999449483254167 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanP6) / (13 : Rat)) = N3.frac (427922836001593525407282099386649925898415978727231151057850491003380751253343668199322111374571796382135472657460279731115671999449483254167) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((587465287469420840089794032386256704179448294146549663481588186482484086814346843977911740047811767657439662597160904616090991429534531 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (427922836001593525407282099386649925898415978727231151057850491003380751253343668199322111374571796382135472657460279731115671999449483254167 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9232625403938471825019398332956882300194748670388782988110303908454569797553161670280417763575563445203943395873441422826333678407682307439154358345295346836273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanH0) - ((q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanP6) / (13 : Rat))) = N3.frac (9232625403938471825019398332956882300194748670388782988110303908454569797553161670280417763575563445203943395873441422826333678407682307439154358345295346836273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((587465287469420840089794032386256704179448294146549663481588186482484086814346843977911740047811767657439662597160904616090991429534531 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (427922836001593525407282099386649925898415978727231151057850491003380751253343668199322111374571796382135472657460279731115671999449483254167 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9232625403938474790524651824000013372659697419872769464133036488166446628457064323709023949247184066506175221655990351025159194607420844070761314530214298213583 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanH0) + ((q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanP6) / (13 : Rat))) = N3.frac (9232625403938474790524651824000013372659697419872769464133036488166446628457064323709023949247184066506175221655990351025159194607420844070761314530214298213583) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((8216887791 : Int) * 1099511627776 - (65735102327 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G017082P05AtanUp - q11EdgeS005G017082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9232625403938474790524651824000013372659697419872769464133036488166446628457064323709023949247184066506175221655990351025159194607420844070761314530214298213583 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9232625404079093953973635694062597419875730596115215067469380113656897353703389193684160291605503254918670217496884755137522955935746298135234855341836139191503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanH0) + ((q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P05AtanUp - q11EdgeS005G017082P05AtanDown)) = N3.frac (9232625404079093953973635694062597419875730596115215067469380113656897353703389193684160291605503254918670217496884755137522955935746298135234855341836139191503) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G017082P05AtanSeries.lo = N3.frac (9232625403938471825019398332956882300194748670388782988110303908454569797553161670280417763575563445203943395873441422826333678407682307439154358345295346836273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5ddae7b7ce4e694
  have hBridge52 : q11EdgeS005G017082P05AtanSeries.hi = N3.frac (9232625404079093953973635694062597419875730596115215067469380113656897353703389193684160291605503254918670217496884755137522955935746298135234855341836139191503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38ca56bd6fe6108e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9232625403938471825019398332956882300194748670388782988110303908454569797553161670280417763575563445203943395873441422826333678407682307439154358345295346836273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9232625403938471825019398332956882300194748670388782988110303908454569797553161670280417763575563445203943395873441422826333678407682307439154358345295346836273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanH0) - ((q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanP6) / (13 : Rat))) = q11EdgeS005G017082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9232625404079093953973635694062597419875730596115215067469380113656897353703389193684160291605503254918670217496884755137522955935746298135234855341836139191503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9232625404079093953973635694062597419875730596115215067469380113656897353703389193684160291605503254918670217496884755137522955935746298135234855341836139191503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanH0) + ((q11EdgeS005G017082P05AtanDown * q11EdgeS005G017082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P05AtanUp - q11EdgeS005G017082P05AtanDown)) = q11EdgeS005G017082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_13378bb17336ec7e : q11EdgeS005G017082P05AtanShifted.lo = N3.frac (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15b4927d8a8d28d3 : q11EdgeS005G017082P05AtanShifted.hi = N3.frac (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanShifted_exact : atanS q11EdgeS005G017082P05AtanReduced = q11EdgeS005G017082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082P05AtanReduced q11EdgeS005G017082P05AtanRatio q11EdgeS005G017082P05AtanIndex q11EdgeS005G017082P05AtanSeries q11EdgeS005G017082P05AtanShifted
    q11EdgeS005G017082P05AtanIndex_exact q11EdgeS005G017082P05AtanRatio_exact q11EdgeS005G017082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P05AtanSeries.lo = N3.frac (9232625403938471825019398332956882300194748670388782988110303908454569797553161670280417763575563445203943395873441422826333678407682307439154358345295346836273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5ddae7b7ce4e694
  have hBridge9 : q11EdgeS005G017082P05AtanSeries.hi = N3.frac (9232625404079093953973635694062597419875730596115215067469380113656897353703389193684160291605503254918670217496884755137522955935746298135234855341836139191503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38ca56bd6fe6108e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9232625403938471825019398332956882300194748670388782988110303908454569797553161670280417763575563445203943395873441422826333678407682307439154358345295346836273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G017082P05AtanSeries.lo) = N3.frac (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9232625404079093953973635694062597419875730596115215067469380113656897353703389193684160291605503254918670217496884755137522955935746298135234855341836139191503 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G017082P05AtanSeries.hi) = N3.frac (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082P05AtanShifted.lo = N3.frac (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13378bb17336ec7e
  have hBridge21 : q11EdgeS005G017082P05AtanShifted.hi = N3.frac (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15b4927d8a8d28d3
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G017082P05AtanSeries.lo) = q11EdgeS005G017082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G017082P05AtanSeries.hi) = q11EdgeS005G017082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_767037113b786118 : q11EdgeS005G017082P05AtanPositive.lo = N3.frac (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f1215e98138bcd7 : q11EdgeS005G017082P05AtanPositive.hi = N3.frac (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P05AtanPositive_exact : atanP q11EdgeS005G017082P05AtanMagnitude = q11EdgeS005G017082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082P05AtanMagnitude q11EdgeS005G017082P05AtanReduced q11EdgeS005G017082P05AtanShifted q11EdgeS005G017082P05AtanPositive
    q11EdgeS005G017082P05AtanReduced_exact q11EdgeS005G017082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P05AtanMagnitude = N3.frac (730479614470341639347) (2322771797837500000000) := by simp only [q11EdgeS005G017082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2322771797837500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (730479614470341639347 : Int) * 1 ≤ (1 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P05AtanShifted.lo = N3.frac (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13378bb17336ec7e
  have hBridge10 : q11EdgeS005G017082P05AtanShifted.hi = N3.frac (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15b4927d8a8d28d3
  have hBridge11 : q11EdgeS005G017082P05AtanPositive.lo = N3.frac (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_767037113b786118
  have hBridge12 : q11EdgeS005G017082P05AtanPositive.hi = N3.frac (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f1215e98138bcd7
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G017082P05AtanShifted.lo = q11EdgeS005G017082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G017082P05AtanShifted.hi = q11EdgeS005G017082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G017082P05AtanValue_exact : atanI q11EdgeS005G017082P05AtanArgument = q11EdgeS005G017082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082P05AtanArgument q11EdgeS005G017082P05AtanMagnitude q11EdgeS005G017082P05AtanPositive q11EdgeS005G017082P05AtanValue
    q11EdgeS005G017082P05AtanMagnitude_exact q11EdgeS005G017082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P05AtanArgument = N3.frac (-730479614470341639347) (2322771797837500000000) := by simp only [q11EdgeS005G017082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2322771797837500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-730479614470341639347 : Int) * 1 < (0 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P05AtanPositive.lo = N3.frac (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_767037113b786118
  have hBridge10 : q11EdgeS005G017082P05AtanPositive.hi = N3.frac (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f1215e98138bcd7
  have hBridge11 : (-q11EdgeS005G017082P05AtanPositive.hi) = N3.frac (-4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-335013838811 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6513268923622187137861959921156934095564092293055292165313178259891533156884574700084379833729466068376735170120669550505004610455993369460382334336354084872393453416210235392 rfl
  have hInt14 : (-4492699218499510735893482767635220684238927294717342899311502188626331242899073992607251612051158444353509815738559607744764203850260687420430022085836540496036542778827066783 : Int) * 1099511627776 < ((-335013838811 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8231719069645983915612453068202986285595771803345693178914307707697501529020281832387310297152569207509433898531924789356014521654947383548336018189990107127606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS005G017082P05AtanPositive.hi)) = N3.frac (-335013838811) 1099511627776 := root129_rdn_cert (-335013838811 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G017082P05AtanPositive.lo) = N3.frac (-4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-335013838809 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6513579911810427100297905635449657222050561054502256986734847802164361591968026486180453672953759996440899849272745985088619984490369553431298286996397311483924862352937189375 rfl
  have hInt19 : (-4492699218486099964593790406594504662291796934379031376176223685370746264002322481040826734815165323532263905033275627113876066998502374627998891014174779347987436457075159649 : Int) * 1099511627776 ≤ (-335013838809 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8231408081457743953176507353910263159109303041898728357492638165424673093936830046291236457928275279445269219379848354772399147620571199577420065529946880516075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS005G017082P05AtanPositive.lo)) = N3.frac (-335013838809) 1099511627776 := root129_rup_cert (-335013838809 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G017082P05AtanValue.lo = N3.frac (-335013838811) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G017082P05AtanValue.hi = N3.frac (-335013838809) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-335013838811 : Int) * 1099511627776 = (-335013838811 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G017082P05AtanPositive.hi)) = q11EdgeS005G017082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-335013838809 : Int) * 1099511627776 = (-335013838809 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G017082P05AtanPositive.lo)) = q11EdgeS005G017082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G017082P05 : EV := ⟨⟨((-3404131511 : Rat) / 274877906944), ((-13616526041 : Rat) / 1099511627776)⟩, ⟨((38286441235 : Rat) / 549755813888), ((76572882471 : Rat) / 1099511627776)⟩, ⟨((-335013838811 : Rat) / 1099511627776), ((-335013838809 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G017082P05AtU_exact : edge q11EdgeS005G017082P05U q11EdgeS005G017082Y = q11EdgeS005G017082P05 := by
  refine q11Edge082_exact q11EdgeS005G017082P05U q11EdgeS005G017082Y q11EdgeS005G017082P05LogArgument q11EdgeS005G017082P05AtanArgument q11EdgeS005G017082P05LogValue q11EdgeS005G017082P05AtanValue q11EdgeS005G017082P05
    q11EdgeS005G017082P05LogArgument_exact q11EdgeS005G017082P05AtanArgument_exact q11EdgeS005G017082P05LogValue_exact q11EdgeS005G017082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P05U = N3.frac (-730479614470341639347) (2271122331711218922500) := by simp only [q11EdgeS005G017082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (2271122331711218922500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-730479614470341639347 : Int) * 1 < (0 : Int) * 2271122331711218922500 := by decide +kernel
  have hBridge19 : q11EdgeS005G017082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082P05LogValue.lo = N3.frac (38286441235) (274877906944) := by simp only [q11EdgeS005G017082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082P05LogValue.hi = N3.frac (76572882471) (549755813888) := by simp only [q11EdgeS005G017082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (38286441235 : Int) * (549755813888 : Int) = (38286441235 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.lo) = N3.frac (38286441235) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (76572882471 : Int) * (1099511627776 : Int) = (76572882471 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.hi) = N3.frac (76572882471) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082P05AtanValue.lo = N3.frac (-335013838811) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082P05AtanValue.hi = N3.frac (-335013838809) (1099511627776) := by simp only [q11EdgeS005G017082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((76572882471 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1022938745305 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1022938745305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (499425082363645388207813558272000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-730479614470341639347 : Int) * (-1022938745305 : Int) * (499425082363645388207813558272000 : Int) = (149447180059434279737663399903167 : Int) * 2271122331711218922500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.hi) - (1 : Rat))) = N3.frac (149447180059434279737663399903167) (499425082363645388207813558272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (-335013838811 : Int) * (15607033823863918381494173696 : Int) = (-4863504354221680646070078125 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082P05AtanValue.lo) = N3.frac (-4863504354221680646070078125) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (499425082363645388207813558272000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (499425082363645388207813558272000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((149447180059434279737663399903167 : Int) * 15607033823863918381494173696 + (-4863504354221680646070078125 : Int) * 499425082363645388207813558272000) * (499425082363645388207813558272000 : Int) = (-6184959275659500936579100096833 : Int) * 499425082363645388207813558272000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P05AtanValue.lo)) = N3.frac (-6184959275659500936579100096833) (499425082363645388207813558272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((38286441235 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-511469372653 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.lo) - (1 : Rat)) = N3.frac (-511469372653) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1248562705909113470519533895680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-730479614470341639347 : Int) * (-511469372653 : Int) * (1248562705909113470519533895680000 : Int) = (373617950148950939151393670577591 : Int) * 2271122331711218922500 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.lo) - (1 : Rat))) = N3.frac (373617950148950939151393670577591) (1248562705909113470519533895680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (-335013838809 : Int) * (15607033823863918381494173696 : Int) = (-4863504354192645998597109375 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082P05AtanValue.hi) = N3.frac (-4863504354192645998597109375) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1248562705909113470519533895680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1248562705909113470519533895680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((373617950148950939151393670577591 : Int) * 15607033823863918381494173696 + (-4863504354192645998597109375 : Int) * 1248562705909113470519533895680000) * (1248562705909113470519533895680000 : Int) = (-15462398186460740736375079422409 : Int) * 1248562705909113470519533895680000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P05AtanValue.hi)) = N3.frac (-15462398186460740736375079422409) (1248562705909113470519533895680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (499425082363645388207813558272000 : Nat) := by decide +kernel
  have hInt79 : (-13616526044 : Int) * 499425082363645388207813558272000 ≤ (-6184959275659500936579100096833 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-6184959275659500936579100096833 : Int) * 1099511627776 < ((-13616526044 : Int)+1) * 499425082363645388207813558272000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P05AtanValue.lo))) = N3.frac (-13616526044) 1099511627776 := root129_rdn_cert (-13616526044 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1248562705909113470519533895680000 : Nat) := by decide +kernel
  have hInt83 : ((-13616526041 : Int)-1) * 1248562705909113470519533895680000 < (-15462398186460740736375079422409 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-15462398186460740736375079422409 : Int) * 1099511627776 ≤ (-13616526041 : Int) * 1248562705909113470519533895680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P05AtanValue.hi))) = N3.frac (-13616526041) 1099511627776 := root129_rup_cert (-13616526041 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082P05.g.lo = N3.frac (-3404131511) (274877906944) := by simp only [q11EdgeS005G017082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-13616526044 : Int) * 274877906944 = (-3404131511 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P05AtanValue.lo))) = q11EdgeS005G017082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082P05.g.hi = N3.frac (-13616526041) (1099511627776) := by simp only [q11EdgeS005G017082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-13616526041 : Int) * 1099511627776 = (-13616526041 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P05AtanValue.hi))) = q11EdgeS005G017082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082P05.l.lo = N3.frac (38286441235) (549755813888) := by simp only [q11EdgeS005G017082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (38286441235 : Int) * 549755813888 = (38286441235 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.lo) = q11EdgeS005G017082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082P05.l.hi = N3.frac (76572882471) (1099511627776) := by simp only [q11EdgeS005G017082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (76572882471 : Int) * 1099511627776 = (76572882471 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P05LogValue.hi) = q11EdgeS005G017082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082P05.a.lo = N3.frac (-335013838811) (1099511627776) := by simp only [q11EdgeS005G017082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-335013838811 : Int) * 1099511627776 = (-335013838811 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082P05AtanValue.lo = q11EdgeS005G017082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082P05.a.hi = N3.frac (-335013838809) (1099511627776) := by simp only [q11EdgeS005G017082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-335013838809 : Int) * 1099511627776 = (-335013838809 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082P05AtanValue.hi = q11EdgeS005G017082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082P05_exact : edge (q11EdgeS005G017082X - pinnedEdge 5) q11EdgeS005G017082Y = q11EdgeS005G017082P05 := by
  rw [q11EdgeS005G017082P05U_exact]
  exact q11EdgeS005G017082P05AtU_exact

end Li2Lean.P0.Q11Data
end
