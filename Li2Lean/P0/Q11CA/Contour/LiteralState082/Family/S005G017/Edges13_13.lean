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

def q11EdgeS005G017082F04U : Rat := ((22953605836954920138181 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082F04LogArgument : Rat := ((548449096217607987688948153518935620133988761 : Rat) / 20631986582389615662979396202888244025000000)
def q11EdgeS005G017082F04AtanArgument : Rat := ((22953605836954920138181 : Rat) / 4645543595675000000000)
theorem q11EdgeS005G017082F04U_exact : q11EdgeS005G017082X + frequencyEdge 4 = q11EdgeS005G017082F04U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 2 + (9 : Int) * 4542244663422437845000) * (4542244663422437845000 : Int) = (22953605836954920138181 : Int) * 4542244663422437845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X + frequencyEdge 4) = N3.frac (22953605836954920138181) (4542244663422437845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082F04U = N3.frac (22953605836954920138181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22953605836954920138181 : Int) * 4542244663422437845000 = (22953605836954920138181 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X + frequencyEdge 4) = q11EdgeS005G017082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082F04LogArgument_exact : q11EdgeS005G017082F04U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082F04LogArgument := by
  have hBridge1 : q11EdgeS005G017082F04U = N3.frac (22953605836954920138181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (22953605836954920138181 : Int) * (22953605836954920138181 : Int) * (20631986582389615662979396202888244025000000 : Int) = (526868020918290979810242528518935620133988761 : Int) * 4542244663422437845000 * 4542244663422437845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F04U * q11EdgeS005G017082F04U) = N3.frac (526868020918290979810242528518935620133988761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04U ^ 2) = (q11EdgeS005G017082F04U * q11EdgeS005G017082F04U) := pow_two q11EdgeS005G017082F04U
  have hBridge8 : (q11EdgeS005G017082F04U ^ 2) = N3.frac (526868020918290979810242528518935620133988761) (20631986582389615662979396202888244025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (825279463295584626519175848115529761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (929108719135000000 : Int) * (929108719135000000 : Int) * (825279463295584626519175848115529761 : Int) = (863243011972680315148225000000000000 : Int) * 908448932684487569 * 908448932684487569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G017082Y * q11EdgeS005G017082Y) = N3.frac (863243011972680315148225000000000000) (825279463295584626519175848115529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G017082Y ^ 2) = (q11EdgeS005G017082Y * q11EdgeS005G017082Y) := pow_two q11EdgeS005G017082Y
  have hBridge16 : (q11EdgeS005G017082Y ^ 2) = N3.frac (863243011972680315148225000000000000) (825279463295584626519175848115529761) := hBridge15.trans hBridge14
  have hInt17 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (825279463295584626519175848115529761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((526868020918290979810242528518935620133988761 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 20631986582389615662979396202888244025000000) * (20631986582389615662979396202888244025000000 : Int) = (548449096217607987688948153518935620133988761 : Int) * 20631986582389615662979396202888244025000000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082F04U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (548449096217607987688948153518935620133988761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082F04LogArgument = N3.frac (548449096217607987688948153518935620133988761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (548449096217607987688948153518935620133988761 : Int) * 20631986582389615662979396202888244025000000 = (548449096217607987688948153518935620133988761 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082F04U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082F04AtanArgument_exact : q11EdgeS005G017082F04U / q11EdgeS005G017082Y = q11EdgeS005G017082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G017082F04U = N3.frac (22953605836954920138181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (22953605836954920138181 : Int) * 908448932684487569 * (4645543595675000000000 : Int) = (22953605836954920138181 : Int) * 4542244663422437845000 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F04U / q11EdgeS005G017082Y) = N3.frac (22953605836954920138181) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082F04AtanArgument = N3.frac (22953605836954920138181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22953605836954920138181 : Int) * 4645543595675000000000 = (22953605836954920138181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082F04U / q11EdgeS005G017082Y) = q11EdgeS005G017082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082F04LogK : Int := 5
def q11EdgeS005G017082F04LogDown : Rat := ((456683300441 : Rat) / 549755813888)
def q11EdgeS005G017082F04LogUp : Rat := ((913366600883 : Rat) / 1099511627776)
def q11EdgeS005G017082F04LogY : Rat := ((-93072513447 : Rat) / 1006439114329)
theorem q11EdgeS005G017082F04LogK_exact : logRed q11EdgeS005G017082F04LogArgument = q11EdgeS005G017082F04LogK := by
  have hBridge1 : q11EdgeS005G017082F04LogArgument = N3.frac (548449096217607987688948153518935620133988761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20631986582389615662979396202888244025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (4411753211081834166813636023212550009132841 : Int) * 548449096217607987688948153518935620133988761 + (-117275282808598987396920780472500237495415202 : Int) * 20631986582389615662979396202888244025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082F04LogArgument.num = (548449096217607987688948153518935620133988761 : Int) ∧ q11EdgeS005G017082F04LogArgument.den = (20631986582389615662979396202888244025000000 : Nat) := N3.canonical hInt2 (4411753211081834166813636023212550009132841) (-117275282808598987396920780472500237495415202) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 548449096217607987688948153518935620133988761 := by decide +kernel
  have hInt6 : (548449096217607987688948153518935620133988761 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 548449096217607987688948153518935620133988761 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 20631986582389615662979396202888244025000000 := by decide +kernel
  have hInt9 : (20631986582389615662979396202888244025000000 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 20631986582389615662979396202888244025000000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (660223570636467701215340678492423808800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (548449096217607987688948153518935620133988761 : Int) * 1 * (660223570636467701215340678492423808800000000 : Int) = (548449096217607987688948153518935620133988761 : Int) * 20631986582389615662979396202888244025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082F04LogArgument / pow2z (5 : Int)) = N3.frac (548449096217607987688948153518935620133988761) (660223570636467701215340678492423808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (660223570636467701215340678492423808800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (548449096217607987688948153518935620133988761 : Int) * 3 ≤ (4 : Int) * 660223570636467701215340678492423808800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (660223570636467701215340678492423808800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 660223570636467701215340678492423808800000000 ≤ (548449096217607987688948153518935620133988761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G017082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 143 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 548449096217607987688948153518935620133988761 : Int) - (Nat.log2 20631986582389615662979396202888244025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G017082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G017082F04LogDown_exact : rdn (q11EdgeS005G017082F04LogArgument / pow2z q11EdgeS005G017082F04LogK) = q11EdgeS005G017082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G017082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G017082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F04LogArgument = N3.frac (548449096217607987688948153518935620133988761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (660223570636467701215340678492423808800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (548449096217607987688948153518935620133988761 : Int) * 1 * (660223570636467701215340678492423808800000000 : Int) = (548449096217607987688948153518935620133988761 : Int) * 20631986582389615662979396202888244025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F04LogArgument / pow2z q11EdgeS005G017082F04LogK) = N3.frac (548449096217607987688948153518935620133988761) (660223570636467701215340678492423808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (660223570636467701215340678492423808800000000 : Nat) := by decide +kernel
  have hInt17 : (913366600882 : Int) * 660223570636467701215340678492423808800000000 ≤ (548449096217607987688948153518935620133988761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (548449096217607987688948153518935620133988761 : Int) * 1099511627776 < ((913366600882 : Int)+1) * 660223570636467701215340678492423808800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082F04LogArgument / pow2z q11EdgeS005G017082F04LogK)) = N3.frac (913366600882) 1099511627776 := root129_rdn_cert (913366600882 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082F04LogDown = N3.frac (456683300441) (549755813888) := by simp only [q11EdgeS005G017082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (913366600882 : Int) * 549755813888 = (456683300441 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082F04LogArgument / pow2z q11EdgeS005G017082F04LogK)) = q11EdgeS005G017082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082F04LogUp_exact : rup (q11EdgeS005G017082F04LogArgument / pow2z q11EdgeS005G017082F04LogK) = q11EdgeS005G017082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G017082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G017082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F04LogArgument = N3.frac (548449096217607987688948153518935620133988761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (660223570636467701215340678492423808800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (548449096217607987688948153518935620133988761 : Int) * 1 * (660223570636467701215340678492423808800000000 : Int) = (548449096217607987688948153518935620133988761 : Int) * 20631986582389615662979396202888244025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F04LogArgument / pow2z q11EdgeS005G017082F04LogK) = N3.frac (548449096217607987688948153518935620133988761) (660223570636467701215340678492423808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (660223570636467701215340678492423808800000000 : Nat) := by decide +kernel
  have hInt17 : ((913366600883 : Int)-1) * 660223570636467701215340678492423808800000000 < (548449096217607987688948153518935620133988761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (548449096217607987688948153518935620133988761 : Int) * 1099511627776 ≤ (913366600883 : Int) * 660223570636467701215340678492423808800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082F04LogArgument / pow2z q11EdgeS005G017082F04LogK)) = N3.frac (913366600883) 1099511627776 := root129_rup_cert (913366600883 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082F04LogUp = N3.frac (913366600883) (1099511627776) := by simp only [q11EdgeS005G017082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (913366600883 : Int) * 1099511627776 = (913366600883 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082F04LogArgument / pow2z q11EdgeS005G017082F04LogK)) = q11EdgeS005G017082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082F04LogY_exact : logCoordinate q11EdgeS005G017082F04LogDown = q11EdgeS005G017082F04LogY := by
  have hBridge1 : q11EdgeS005G017082F04LogDown = N3.frac (456683300441) (549755813888) := by simp only [q11EdgeS005G017082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((456683300441 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-93072513447 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082F04LogDown - (1 : Rat)) = N3.frac (-93072513447) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((456683300441 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1006439114329 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082F04LogDown + (1 : Rat)) = N3.frac (1006439114329) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-93072513447 : Int) * 549755813888 * (1006439114329 : Int) = (-93072513447 : Int) * 549755813888 * (1006439114329 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082F04LogDown - (1 : Rat)) / (q11EdgeS005G017082F04LogDown + (1 : Rat))) = N3.frac (-93072513447) (1006439114329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082F04LogDown = ((q11EdgeS005G017082F04LogDown - (1 : Rat)) / (q11EdgeS005G017082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082F04LogDown = N3.frac (-93072513447) (1006439114329) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-93072513447 : Int) * 1006439114329 = (-93072513447 : Int) * 1006439114329 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082F04LogDown = q11EdgeS005G017082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082F04LogH0 : Rat := ((411697699115649817377573212496901113672683785900437759699290087986249205439497761384187157806507925876647156602983647529292 : Rat) / 410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385)
def q11EdgeS005G017082F04LogH1 : Rat := ((407377626178139617995271932959567450102487439425202773317764405437636447236570427638751556029315169 : Rat) / 1215855711694926609050366020185405367932962624379430416894366535204460207446083395545235063582357955)
def q11EdgeS005G017082F04LogH2 : Rat := ((80515274476117932113715725185852045206499934371391410365994755287465693792 : Rat) / 400115863964503237089974144492386564053479513722076875474416729179230645585)
def q11EdgeS005G017082F04LogH3 : Rat := ((11361664520563820000227589901519742671267801936215 : Rat) / 79002485108807114830752205658420645280454620152237)
def q11EdgeS005G017082F04LogH4 : Rat := ((11220079034198839226718932 : Rat) / 100279049394282851378903859)
def q11EdgeS005G017082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082F04LogP1 : Rat := ((8662492759341995821809 : Rat) / 1012919690851341933120241)
def q11EdgeS005G017082F04LogP2 : Rat := ((75038780805652504741174394704196813280032481 : Rat) / 1026006300114378114685093579979488899746163898081)
def q11EdgeS005G017082F04LogP3 : Rat := ((650022895398815958099810906752750047905806332566288712189808178129 : Rat) / 1039261984323385031402530245434770296242803931745654222011472023842157521)
def q11EdgeS005G017082F04LogP4 : Rat := ((5630818624798762768519843087410810034423358690116132212976452644735958391784296415015361 : Rat) / 1052688927874395332511139411415935383491742531930242785189927736107757755364574368437432955482561)
def q11EdgeS005G017082F04LogP5 : Rat := ((48776925566487336757507409992778721752719673193303720298647415274357018771958798392991723982585029912553808049 : Rat) / 1066289343385163105975491927120968069430283573355616486717555921265392965881294990924741136473749637039801805530591617201)
def q11EdgeS005G017082F04LogP6 : Rat := ((422529764542660032471529737555065399503097415295149793889340365447456671190807591164614934567168816908855627131503104180650193940641 : Rat) / 1080065472059779794767169649516308114273880519604471459199920424678451815753742994112898447014857543141929181265740543576442354610299256176865441)
theorem q11EdgeS005G017082F04LogH6_exact : hsum (q11EdgeS005G017082F04LogY ^ 2) 6 0 = q11EdgeS005G017082F04LogH6 := by
  have hBridge1 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge8 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082F04LogH5_exact : hsum (q11EdgeS005G017082F04LogY ^ 2) 5 1 = q11EdgeS005G017082F04LogH5 := by
  have hBridge1 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge8 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8662492759341995821809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1012919690851341933120241 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH6)) = q11EdgeS005G017082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F04LogY ^ 2) 5 0 q11EdgeS005G017082F04LogH6 q11EdgeS005G017082F04LogH5 q11EdgeS005G017082F04LogH6_exact hBridge32
theorem q11EdgeS005G017082F04LogH4_exact : hsum (q11EdgeS005G017082F04LogY ^ 2) 4 2 = q11EdgeS005G017082F04LogH4 := by
  have hBridge1 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge8 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F04LogH4 = N3.frac (11220079034198839226718932) (100279049394282851378903859) := by simp only [q11EdgeS005G017082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11142116599364761264322651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8662492759341995821809 : Int) * (1 : Int) * (11142116599364761264322651 : Int) = (8662492759341995821809 : Int) * 1012919690851341933120241 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH5) = N3.frac (8662492759341995821809) (11142116599364761264322651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11142116599364761264322651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100279049394282851378903859 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11142116599364761264322651 + (8662492759341995821809 : Int) * 9) * (100279049394282851378903859 : Int) = (11220079034198839226718932 : Int) * 9 * 11142116599364761264322651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH5)) = N3.frac (11220079034198839226718932) (100279049394282851378903859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100279049394282851378903859 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (100279049394282851378903859 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11220079034198839226718932 : Int) * 100279049394282851378903859 = (11220079034198839226718932 : Int) * 100279049394282851378903859 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH5)) = q11EdgeS005G017082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F04LogY ^ 2) 4 1 q11EdgeS005G017082F04LogH5 q11EdgeS005G017082F04LogH4 q11EdgeS005G017082F04LogH5_exact hBridge32
theorem q11EdgeS005G017082F04LogH3_exact : hsum (q11EdgeS005G017082F04LogY ^ 2) 3 3 = q11EdgeS005G017082F04LogH3 := by
  have hBridge1 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge8 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F04LogH3 = N3.frac (11361664520563820000227589901519742671267801936215) (79002485108807114830752205658420645280454620152237) := by simp only [q11EdgeS005G017082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F04LogH4 = N3.frac (11220079034198839226718932) (100279049394282851378903859) := by simp only [q11EdgeS005G017082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (100279049394282851378903859 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11286069301258159261536029379774377897207802878891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8662492759341995821809 : Int) * (11220079034198839226718932 : Int) * (11286069301258159261536029379774377897207802878891 : Int) = (10799317043665819813080074535052110579999865332 : Int) * 1012919690851341933120241 * 100279049394282851378903859 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH4) = N3.frac (10799317043665819813080074535052110579999865332) (11286069301258159261536029379774377897207802878891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11286069301258159261536029379774377897207802878891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (79002485108807114830752205658420645280454620152237 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11286069301258159261536029379774377897207802878891 + (10799317043665819813080074535052110579999865332 : Int) * 7) * (79002485108807114830752205658420645280454620152237 : Int) = (11361664520563820000227589901519742671267801936215 : Int) * 7 * 11286069301258159261536029379774377897207802878891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH4)) = N3.frac (11361664520563820000227589901519742671267801936215) (79002485108807114830752205658420645280454620152237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79002485108807114830752205658420645280454620152237 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (79002485108807114830752205658420645280454620152237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11361664520563820000227589901519742671267801936215 : Int) * 79002485108807114830752205658420645280454620152237 = (11361664520563820000227589901519742671267801936215 : Int) * 79002485108807114830752205658420645280454620152237 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH4)) = q11EdgeS005G017082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F04LogY ^ 2) 3 2 q11EdgeS005G017082F04LogH4 q11EdgeS005G017082F04LogH3 q11EdgeS005G017082F04LogH4_exact hBridge32
theorem q11EdgeS005G017082F04LogH2_exact : hsum (q11EdgeS005G017082F04LogY ^ 2) 2 4 = q11EdgeS005G017082F04LogH2 := by
  have hBridge1 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge8 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F04LogH2 = N3.frac (80515274476117932113715725185852045206499934371391410365994755287465693792) (400115863964503237089974144492386564053479513722076875474416729179230645585) := by simp only [q11EdgeS005G017082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F04LogH3 = N3.frac (11361664520563820000227589901519742671267801936215) (79002485108807114830752205658420645280454620152237) := by simp only [q11EdgeS005G017082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (79002485108807114830752205658420645280454620152237 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (80023172792900647417994828898477312810695902744415375094883345835846129117 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8662492759341995821809 : Int) * (11361664520563820000227589901519742671267801936215 : Int) * (80023172792900647417994828898477312810695902744415375094883345835846129117 : Int) = (98420336643456939144179257474946479160806325395207054222281890323912935 : Int) * 1012919690851341933120241 * 79002485108807114830752205658420645280454620152237 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH3) = N3.frac (98420336643456939144179257474946479160806325395207054222281890323912935) (80023172792900647417994828898477312810695902744415375094883345835846129117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (80023172792900647417994828898477312810695902744415375094883345835846129117 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (400115863964503237089974144492386564053479513722076875474416729179230645585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 80023172792900647417994828898477312810695902744415375094883345835846129117 + (98420336643456939144179257474946479160806325395207054222281890323912935 : Int) * 5) * (400115863964503237089974144492386564053479513722076875474416729179230645585 : Int) = (80515274476117932113715725185852045206499934371391410365994755287465693792 : Int) * 5 * 80023172792900647417994828898477312810695902744415375094883345835846129117 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH3)) = N3.frac (80515274476117932113715725185852045206499934371391410365994755287465693792) (400115863964503237089974144492386564053479513722076875474416729179230645585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (400115863964503237089974144492386564053479513722076875474416729179230645585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (400115863964503237089974144492386564053479513722076875474416729179230645585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (80515274476117932113715725185852045206499934371391410365994755287465693792 : Int) * 400115863964503237089974144492386564053479513722076875474416729179230645585 = (80515274476117932113715725185852045206499934371391410365994755287465693792 : Int) * 400115863964503237089974144492386564053479513722076875474416729179230645585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH3)) = q11EdgeS005G017082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F04LogY ^ 2) 2 3 q11EdgeS005G017082F04LogH3 q11EdgeS005G017082F04LogH2 q11EdgeS005G017082F04LogH3_exact hBridge32
theorem q11EdgeS005G017082F04LogH1_exact : hsum (q11EdgeS005G017082F04LogY ^ 2) 1 5 = q11EdgeS005G017082F04LogH1 := by
  have hBridge1 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge8 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F04LogH1 = N3.frac (407377626178139617995271932959567450102487439425202773317764405437636447236570427638751556029315169) (1215855711694926609050366020185405367932962624379430416894366535204460207446083395545235063582357955) := by simp only [q11EdgeS005G017082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F04LogH2 = N3.frac (80515274476117932113715725185852045206499934371391410365994755287465693792) (400115863964503237089974144492386564053479513722076875474416729179230645585) := by simp only [q11EdgeS005G017082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (400115863964503237089974144492386564053479513722076875474416729179230645585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (405285237231642203016788673395135122644320874793143472298122178401486735815361131848411687860785985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8662492759341995821809 : Int) * (80515274476117932113715725185852045206499934371391410365994755287465693792 : Int) * (405285237231642203016788673395135122644320874793143472298122178401486735815361131848411687860785985 : Int) = (697462982165804992827753188144109152722188210686433673214075678716570473736431930113289389509728 : Int) * 1012919690851341933120241 * 400115863964503237089974144492386564053479513722076875474416729179230645585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH2) = N3.frac (697462982165804992827753188144109152722188210686433673214075678716570473736431930113289389509728) (405285237231642203016788673395135122644320874793143472298122178401486735815361131848411687860785985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (405285237231642203016788673395135122644320874793143472298122178401486735815361131848411687860785985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1215855711694926609050366020185405367932962624379430416894366535204460207446083395545235063582357955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 405285237231642203016788673395135122644320874793143472298122178401486735815361131848411687860785985 + (697462982165804992827753188144109152722188210686433673214075678716570473736431930113289389509728 : Int) * 3) * (1215855711694926609050366020185405367932962624379430416894366535204460207446083395545235063582357955 : Int) = (407377626178139617995271932959567450102487439425202773317764405437636447236570427638751556029315169 : Int) * 3 * 405285237231642203016788673395135122644320874793143472298122178401486735815361131848411687860785985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH2)) = N3.frac (407377626178139617995271932959567450102487439425202773317764405437636447236570427638751556029315169) (1215855711694926609050366020185405367932962624379430416894366535204460207446083395545235063582357955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1215855711694926609050366020185405367932962624379430416894366535204460207446083395545235063582357955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1215855711694926609050366020185405367932962624379430416894366535204460207446083395545235063582357955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (407377626178139617995271932959567450102487439425202773317764405437636447236570427638751556029315169 : Int) * 1215855711694926609050366020185405367932962624379430416894366535204460207446083395545235063582357955 = (407377626178139617995271932959567450102487439425202773317764405437636447236570427638751556029315169 : Int) * 1215855711694926609050366020185405367932962624379430416894366535204460207446083395545235063582357955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH2)) = q11EdgeS005G017082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F04LogY ^ 2) 1 4 q11EdgeS005G017082F04LogH2 q11EdgeS005G017082F04LogH1 q11EdgeS005G017082F04LogH2_exact hBridge32
theorem q11EdgeS005G017082F04LogH0_exact : hsum (q11EdgeS005G017082F04LogY ^ 2) 0 6 = q11EdgeS005G017082F04LogH0 := by
  have hBridge1 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge8 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F04LogH0 = N3.frac (411697699115649817377573212496901113672683785900437759699290087986249205439497761384187157806507925876647156602983647529292) (410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385) := by simp only [q11EdgeS005G017082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F04LogH1 = N3.frac (407377626178139617995271932959567450102487439425202773317764405437636447236570427638751556029315169) (1215855711694926609050366020185405367932962624379430416894366535204460207446083395545235063582357955) := by simp only [q11EdgeS005G017082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1215855711694926609050366020185405367932962624379430416894366535204460207446083395545235063582357955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8662492759341995821809 : Int) * (407377626178139617995271932959567450102487439425202773317764405437636447236570427638751556029315169 : Int) * (410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 : Int) = (1176301912362021577008820555328406942024610158525412313031058299072913575199189878161820264114315616323461473705874906907 : Int) * 1012919690851341933120241 * 1215855711694926609050366020185405367932962624379430416894366535204460207446083395545235063582357955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH1) = N3.frac (1176301912362021577008820555328406942024610158525412313031058299072913575199189878161820264114315616323461473705874906907) (410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 + (1176301912362021577008820555328406942024610158525412313031058299072913575199189878161820264114315616323461473705874906907 : Int) * 1) * (410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 : Int) = (411697699115649817377573212496901113672683785900437759699290087986249205439497761384187157806507925876647156602983647529292 : Int) * 1 * 410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH1)) = N3.frac (411697699115649817377573212496901113672683785900437759699290087986249205439497761384187157806507925876647156602983647529292) (410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (411697699115649817377573212496901113672683785900437759699290087986249205439497761384187157806507925876647156602983647529292 : Int) * 410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 = (411697699115649817377573212496901113672683785900437759699290087986249205439497761384187157806507925876647156602983647529292 : Int) * 410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082F04LogY ^ 2) * q11EdgeS005G017082F04LogH1)) = q11EdgeS005G017082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F04LogY ^ 2) 0 5 q11EdgeS005G017082F04LogH1 q11EdgeS005G017082F04LogH0 q11EdgeS005G017082F04LogH1_exact hBridge32
theorem q11EdgeS005G017082F04LogP0_exact : (q11EdgeS005G017082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082F04LogP0 := by
  have hBridge1 : q11EdgeS005G017082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082F04LogP1_exact : (q11EdgeS005G017082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082F04LogP1 := by
  have hBridge1 : q11EdgeS005G017082F04LogP1 = N3.frac (8662492759341995821809) (1012919690851341933120241) := by simp only [q11EdgeS005G017082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge10 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8662492759341995821809 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1 * 1012919690851341933120241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F04LogP0 * (q11EdgeS005G017082F04LogY ^ 2)) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8662492759341995821809 : Int) * 1012919690851341933120241 = (8662492759341995821809 : Int) * 1012919690851341933120241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F04LogP0 * (q11EdgeS005G017082F04LogY ^ 2)) = q11EdgeS005G017082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F04LogY ^ 2) 0 q11EdgeS005G017082F04LogP0 q11EdgeS005G017082F04LogP1 q11EdgeS005G017082F04LogP0_exact hBridge19
theorem q11EdgeS005G017082F04LogP2_exact : (q11EdgeS005G017082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082F04LogP2 := by
  have hBridge1 : q11EdgeS005G017082F04LogP2 = N3.frac (75038780805652504741174394704196813280032481) (1026006300114378114685093579979488899746163898081) := by simp only [q11EdgeS005G017082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F04LogP1 = N3.frac (8662492759341995821809) (1012919690851341933120241) := by simp only [q11EdgeS005G017082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge10 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge9.trans hBridge8
  have hInt11 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1026006300114378114685093579979488899746163898081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8662492759341995821809 : Int) * (8662492759341995821809 : Int) * (1026006300114378114685093579979488899746163898081 : Int) = (75038780805652504741174394704196813280032481 : Int) * 1012919690851341933120241 * 1012919690851341933120241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F04LogP1 * (q11EdgeS005G017082F04LogY ^ 2)) = N3.frac (75038780805652504741174394704196813280032481) (1026006300114378114685093579979488899746163898081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1026006300114378114685093579979488899746163898081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1026006300114378114685093579979488899746163898081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75038780805652504741174394704196813280032481 : Int) * 1026006300114378114685093579979488899746163898081 = (75038780805652504741174394704196813280032481 : Int) * 1026006300114378114685093579979488899746163898081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F04LogP1 * (q11EdgeS005G017082F04LogY ^ 2)) = q11EdgeS005G017082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F04LogY ^ 2) 1 q11EdgeS005G017082F04LogP1 q11EdgeS005G017082F04LogP2 q11EdgeS005G017082F04LogP1_exact hBridge19
theorem q11EdgeS005G017082F04LogP3_exact : (q11EdgeS005G017082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082F04LogP3 := by
  have hBridge1 : q11EdgeS005G017082F04LogP3 = N3.frac (650022895398815958099810906752750047905806332566288712189808178129) (1039261984323385031402530245434770296242803931745654222011472023842157521) := by simp only [q11EdgeS005G017082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F04LogP2 = N3.frac (75038780805652504741174394704196813280032481) (1026006300114378114685093579979488899746163898081) := by simp only [q11EdgeS005G017082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge10 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge9.trans hBridge8
  have hInt11 : (1026006300114378114685093579979488899746163898081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1039261984323385031402530245434770296242803931745654222011472023842157521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75038780805652504741174394704196813280032481 : Int) * (8662492759341995821809 : Int) * (1039261984323385031402530245434770296242803931745654222011472023842157521 : Int) = (650022895398815958099810906752750047905806332566288712189808178129 : Int) * 1026006300114378114685093579979488899746163898081 * 1012919690851341933120241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F04LogP2 * (q11EdgeS005G017082F04LogY ^ 2)) = N3.frac (650022895398815958099810906752750047905806332566288712189808178129) (1039261984323385031402530245434770296242803931745654222011472023842157521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1039261984323385031402530245434770296242803931745654222011472023842157521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1039261984323385031402530245434770296242803931745654222011472023842157521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (650022895398815958099810906752750047905806332566288712189808178129 : Int) * 1039261984323385031402530245434770296242803931745654222011472023842157521 = (650022895398815958099810906752750047905806332566288712189808178129 : Int) * 1039261984323385031402530245434770296242803931745654222011472023842157521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F04LogP2 * (q11EdgeS005G017082F04LogY ^ 2)) = q11EdgeS005G017082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F04LogY ^ 2) 2 q11EdgeS005G017082F04LogP2 q11EdgeS005G017082F04LogP3 q11EdgeS005G017082F04LogP2_exact hBridge19
theorem q11EdgeS005G017082F04LogP4_exact : (q11EdgeS005G017082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082F04LogP4 := by
  have hBridge1 : q11EdgeS005G017082F04LogP4 = N3.frac (5630818624798762768519843087410810034423358690116132212976452644735958391784296415015361) (1052688927874395332511139411415935383491742531930242785189927736107757755364574368437432955482561) := by simp only [q11EdgeS005G017082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F04LogP3 = N3.frac (650022895398815958099810906752750047905806332566288712189808178129) (1039261984323385031402530245434770296242803931745654222011472023842157521) := by simp only [q11EdgeS005G017082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge10 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge9.trans hBridge8
  have hInt11 : (1039261984323385031402530245434770296242803931745654222011472023842157521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1052688927874395332511139411415935383491742531930242785189927736107757755364574368437432955482561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (650022895398815958099810906752750047905806332566288712189808178129 : Int) * (8662492759341995821809 : Int) * (1052688927874395332511139411415935383491742531930242785189927736107757755364574368437432955482561 : Int) = (5630818624798762768519843087410810034423358690116132212976452644735958391784296415015361 : Int) * 1039261984323385031402530245434770296242803931745654222011472023842157521 * 1012919690851341933120241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F04LogP3 * (q11EdgeS005G017082F04LogY ^ 2)) = N3.frac (5630818624798762768519843087410810034423358690116132212976452644735958391784296415015361) (1052688927874395332511139411415935383491742531930242785189927736107757755364574368437432955482561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1052688927874395332511139411415935383491742531930242785189927736107757755364574368437432955482561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1052688927874395332511139411415935383491742531930242785189927736107757755364574368437432955482561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5630818624798762768519843087410810034423358690116132212976452644735958391784296415015361 : Int) * 1052688927874395332511139411415935383491742531930242785189927736107757755364574368437432955482561 = (5630818624798762768519843087410810034423358690116132212976452644735958391784296415015361 : Int) * 1052688927874395332511139411415935383491742531930242785189927736107757755364574368437432955482561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F04LogP3 * (q11EdgeS005G017082F04LogY ^ 2)) = q11EdgeS005G017082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F04LogY ^ 2) 3 q11EdgeS005G017082F04LogP3 q11EdgeS005G017082F04LogP4 q11EdgeS005G017082F04LogP3_exact hBridge19
theorem q11EdgeS005G017082F04LogP5_exact : (q11EdgeS005G017082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082F04LogP5 := by
  have hBridge1 : q11EdgeS005G017082F04LogP5 = N3.frac (48776925566487336757507409992778721752719673193303720298647415274357018771958798392991723982585029912553808049) (1066289343385163105975491927120968069430283573355616486717555921265392965881294990924741136473749637039801805530591617201) := by simp only [q11EdgeS005G017082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F04LogP4 = N3.frac (5630818624798762768519843087410810034423358690116132212976452644735958391784296415015361) (1052688927874395332511139411415935383491742531930242785189927736107757755364574368437432955482561) := by simp only [q11EdgeS005G017082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge10 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge9.trans hBridge8
  have hInt11 : (1052688927874395332511139411415935383491742531930242785189927736107757755364574368437432955482561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1066289343385163105975491927120968069430283573355616486717555921265392965881294990924741136473749637039801805530591617201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5630818624798762768519843087410810034423358690116132212976452644735958391784296415015361 : Int) * (8662492759341995821809 : Int) * (1066289343385163105975491927120968069430283573355616486717555921265392965881294990924741136473749637039801805530591617201 : Int) = (48776925566487336757507409992778721752719673193303720298647415274357018771958798392991723982585029912553808049 : Int) * 1052688927874395332511139411415935383491742531930242785189927736107757755364574368437432955482561 * 1012919690851341933120241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F04LogP4 * (q11EdgeS005G017082F04LogY ^ 2)) = N3.frac (48776925566487336757507409992778721752719673193303720298647415274357018771958798392991723982585029912553808049) (1066289343385163105975491927120968069430283573355616486717555921265392965881294990924741136473749637039801805530591617201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1066289343385163105975491927120968069430283573355616486717555921265392965881294990924741136473749637039801805530591617201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1066289343385163105975491927120968069430283573355616486717555921265392965881294990924741136473749637039801805530591617201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (48776925566487336757507409992778721752719673193303720298647415274357018771958798392991723982585029912553808049 : Int) * 1066289343385163105975491927120968069430283573355616486717555921265392965881294990924741136473749637039801805530591617201 = (48776925566487336757507409992778721752719673193303720298647415274357018771958798392991723982585029912553808049 : Int) * 1066289343385163105975491927120968069430283573355616486717555921265392965881294990924741136473749637039801805530591617201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F04LogP4 * (q11EdgeS005G017082F04LogY ^ 2)) = q11EdgeS005G017082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F04LogY ^ 2) 4 q11EdgeS005G017082F04LogP4 q11EdgeS005G017082F04LogP5 q11EdgeS005G017082F04LogP4_exact hBridge19
theorem q11EdgeS005G017082F04LogP6_exact : (q11EdgeS005G017082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082F04LogP6 := by
  have hBridge1 : q11EdgeS005G017082F04LogP6 = N3.frac (422529764542660032471529737555065399503097415295149793889340365447456671190807591164614934567168816908855627131503104180650193940641) (1080065472059779794767169649516308114273880519604471459199920424678451815753742994112898447014857543141929181265740543576442354610299256176865441) := by simp only [q11EdgeS005G017082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F04LogP5 = N3.frac (48776925566487336757507409992778721752719673193303720298647415274357018771958798392991723982585029912553808049) (1066289343385163105975491927120968069430283573355616486717555921265392965881294990924741136473749637039801805530591617201) := by simp only [q11EdgeS005G017082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge10 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge9.trans hBridge8
  have hInt11 : (1066289343385163105975491927120968069430283573355616486717555921265392965881294990924741136473749637039801805530591617201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1080065472059779794767169649516308114273880519604471459199920424678451815753742994112898447014857543141929181265740543576442354610299256176865441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (48776925566487336757507409992778721752719673193303720298647415274357018771958798392991723982585029912553808049 : Int) * (8662492759341995821809 : Int) * (1080065472059779794767169649516308114273880519604471459199920424678451815753742994112898447014857543141929181265740543576442354610299256176865441 : Int) = (422529764542660032471529737555065399503097415295149793889340365447456671190807591164614934567168816908855627131503104180650193940641 : Int) * 1066289343385163105975491927120968069430283573355616486717555921265392965881294990924741136473749637039801805530591617201 * 1012919690851341933120241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F04LogP5 * (q11EdgeS005G017082F04LogY ^ 2)) = N3.frac (422529764542660032471529737555065399503097415295149793889340365447456671190807591164614934567168816908855627131503104180650193940641) (1080065472059779794767169649516308114273880519604471459199920424678451815753742994112898447014857543141929181265740543576442354610299256176865441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1080065472059779794767169649516308114273880519604471459199920424678451815753742994112898447014857543141929181265740543576442354610299256176865441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1080065472059779794767169649516308114273880519604471459199920424678451815753742994112898447014857543141929181265740543576442354610299256176865441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (422529764542660032471529737555065399503097415295149793889340365447456671190807591164614934567168816908855627131503104180650193940641 : Int) * 1080065472059779794767169649516308114273880519604471459199920424678451815753742994112898447014857543141929181265740543576442354610299256176865441 = (422529764542660032471529737555065399503097415295149793889340365447456671190807591164614934567168816908855627131503104180650193940641 : Int) * 1080065472059779794767169649516308114273880519604471459199920424678451815753742994112898447014857543141929181265740543576442354610299256176865441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F04LogP5 * (q11EdgeS005G017082F04LogY ^ 2)) = q11EdgeS005G017082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F04LogY ^ 2) 5 q11EdgeS005G017082F04LogP5 q11EdgeS005G017082F04LogP6 q11EdgeS005G017082F04LogP5_exact hBridge19
def q11EdgeS005G017082F04LogPositive : QI := ⟨((1803337526501 : Rat) / 549755813888), ((901668763251 : Rat) / 274877906944)⟩
theorem q11EdgeS005G017082F04LogPositive_exact : logPos q11EdgeS005G017082F04LogArgument q11EdgeS005G017082F04LogK = q11EdgeS005G017082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082F04LogArgument q11EdgeS005G017082F04LogK q11EdgeS005G017082F04LogDown q11EdgeS005G017082F04LogUp q11EdgeS005G017082F04LogY q11EdgeS005G017082F04LogH0 q11EdgeS005G017082F04LogP6 q11EdgeS005G017082F04LogPositive
    q11EdgeS005G017082F04LogDown_exact q11EdgeS005G017082F04LogUp_exact q11EdgeS005G017082F04LogY_exact q11EdgeS005G017082F04LogH0_exact q11EdgeS005G017082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F04LogDown = N3.frac (456683300441) (549755813888) := by simp only [q11EdgeS005G017082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082F04LogUp = N3.frac (913366600883) (1099511627776) := by simp only [q11EdgeS005G017082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082F04LogY = N3.frac (-93072513447) (1006439114329) := by simp only [q11EdgeS005G017082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082F04LogH0 = N3.frac (411697699115649817377573212496901113672683785900437759699290087986249205439497761384187157806507925876647156602983647529292) (410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385) := by simp only [q11EdgeS005G017082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082F04LogP6 = N3.frac (422529764542660032471529737555065399503097415295149793889340365447456671190807591164614934567168816908855627131503104180650193940641) (1080065472059779794767169649516308114273880519604471459199920424678451815753742994112898447014857543141929181265740543576442354610299256176865441) := by simp only [q11EdgeS005G017082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (456683300441 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1006439114329 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-93072513447 : Int) * 1 < (0 : Int) * 1006439114329 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G017082F04LogY) = N3.frac (93072513447) (1006439114329) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-93072513447) (1006439114329))
  have hInt18 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-93072513447 : Int) * (411697699115649817377573212496901113672683785900437759699290087986249205439497761384187157806507925876647156602983647529292 : Int) * (413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665 : Int) = (-38317739637040277636017277096344817348130137219797362392798731390453992324360720941356156578110919955266321746205510374991137996389524 : Int) * 1006439114329 * 410521397203287795800564391941572706730659175741912347386259029687176291864298571506025337542393610260323695129277772622385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogH0) = N3.frac (-38317739637040277636017277096344817348130137219797362392798731390453992324360720941356156578110919955266321746205510374991137996389524) (413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-38317739637040277636017277096344817348130137219797362392798731390453992324360720941356156578110919955266321746205510374991137996389524 : Int) * (413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665 : Int) = (-76635479274080555272034554192689634696260274439594724785597462780907984648721441882712313156221839910532643492411020749982275992779048 : Int) * 1 * 413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogH0)) = N3.frac (-76635479274080555272034554192689634696260274439594724785597462780907984648721441882712313156221839910532643492411020749982275992779048) (413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1080065472059779794767169649516308114273880519604471459199920424678451815753742994112898447014857543141929181265740543576442354610299256176865441 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1087020137117178071988239610825282481771680433088690576785326171160658600058098988561674174048752759623868113137532011867381673482712933328291937019448004089 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (93072513447 : Int) * (422529764542660032471529737555065399503097415295149793889340365447456671190807591164614934567168816908855627131503104180650193940641 : Int) * (1087020137117178071988239610825282481771680433088690576785326171160658600058098988561674174048752759623868113137532011867381673482712933328291937019448004089 : Int) = (39325907192154469677355908143254205298216461303208772665644909593068305201356297031458301888079844836468546329578440701175807092743467392299527 : Int) * 1006439114329 * 1080065472059779794767169649516308114273880519604471459199920424678451815753742994112898447014857543141929181265740543576442354610299256176865441 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G017082F04LogY) * q11EdgeS005G017082F04LogP6) = N3.frac (39325907192154469677355908143254205298216461303208772665644909593068305201356297031458301888079844836468546329578440701175807092743467392299527) (1087020137117178071988239610825282481771680433088690576785326171160658600058098988561674174048752759623868113137532011867381673482712933328291937019448004089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1006439114329 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-93072513447 : Int) * (-93072513447 : Int) * (1012919690851341933120241 : Int) = (8662492759341995821809 : Int) * 1006439114329 * 1006439114329 := by decide +kernel
  have hBridge37 : (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) = N3.frac (8662492759341995821809) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G017082F04LogY ^ 2) = (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogY) := pow_two q11EdgeS005G017082F04LogY
  have hBridge39 : (q11EdgeS005G017082F04LogY ^ 2) = N3.frac (8662492759341995821809) (1012919690851341933120241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1012919690851341933120241 - (8662492759341995821809 : Int) * 1) * (1012919690851341933120241 : Int) = (1004257198091999937298432 : Int) * 1 * 1012919690851341933120241 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G017082F04LogY ^ 2)) = N3.frac (1004257198091999937298432) (1012919690851341933120241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1087020137117178071988239610825282481771680433088690576785326171160658600058098988561674174048752759623868113137532011867381673482712933328291937019448004089 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1012919690851341933120241 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1077723937080705038653775927479497883605072856229371743093583159789689560776986849369251473534053867350031702868392786345161452889220011135212827617397833728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1004257198091999937298432 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (39325907192154469677355908143254205298216461303208772665644909593068305201356297031458301888079844836468546329578440701175807092743467392299527 : Int) * 1012919690851341933120241 * (1077723937080705038653775927479497883605072856229371743093583159789689560776986849369251473534053867350031702868392786345161452889220011135212827617397833728 : Int) = (39325907192154469677355908143254205298216461303208772665644909593068305201356297031458301888079844836468546329578440701175807092743467392299527 : Int) * 1087020137117178071988239610825282481771680433088690576785326171160658600058098988561674174048752759623868113137532011867381673482712933328291937019448004089 * (1004257198091999937298432 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G017082F04LogY) * q11EdgeS005G017082F04LogP6) / ((1 : Rat) - (q11EdgeS005G017082F04LogY ^ 2))) = N3.frac (39325907192154469677355908143254205298216461303208772665644909593068305201356297031458301888079844836468546329578440701175807092743467392299527) (1077723937080705038653775927479497883605072856229371743093583159789689560776986849369251473534053867350031702868392786345161452889220011135212827617397833728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1077723937080705038653775927479497883605072856229371743093583159789689560776986849369251473534053867350031702868392786345161452889220011135212827617397833728 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (538861968540352519326887963739748941802536428114685871546791579894844780388493424684625736767026933675015851434196393172580726444610005567606413808698916864 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (39325907192154469677355908143254205298216461303208772665644909593068305201356297031458301888079844836468546329578440701175807092743467392299527 : Int) * (538861968540352519326887963739748941802536428114685871546791579894844780388493424684625736767026933675015851434196393172580726444610005567606413808698916864 : Int) = (39325907192154469677355908143254205298216461303208772665644909593068305201356297031458301888079844836468546329578440701175807092743467392299527 : Int) * 1 * 1077723937080705038653775927479497883605072856229371743093583159789689560776986849369251473534053867350031702868392786345161452889220011135212827617397833728 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G017082F04LogY) * q11EdgeS005G017082F04LogP6) / ((1 : Rat) - (q11EdgeS005G017082F04LogY ^ 2)))) = N3.frac (39325907192154469677355908143254205298216461303208772665644909593068305201356297031458301888079844836468546329578440701175807092743467392299527) (538861968540352519326887963739748941802536428114685871546791579894844780388493424684625736767026933675015851434196393172580726444610005567606413808698916864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G017082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G017082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G017082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G017082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((913366600883 : Int) * 549755813888 - (456683300441 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G017082F04LogUp - q11EdgeS005G017082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (913366600882 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (456683300441 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (913366600882 : Int) = (1 : Int) * 1099511627776 * (456683300441 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082F04LogUp - q11EdgeS005G017082F04LogDown) / q11EdgeS005G017082F04LogDown) = N3.frac (1) (913366600882) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (538861968540352519326887963739748941802536428114685871546791579894844780388493424684625736767026933675015851434196393172580726444610005567606413808698916864 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-76635479274080555272034554192689634696260274439594724785597462780907984648721441882712313156221839910532643492411020749982275992779048 : Int) * 538861968540352519326887963739748941802536428114685871546791579894844780388493424684625736767026933675015851434196393172580726444610005567606413808698916864 - (39325907192154469677355908143254205298216461303208772665644909593068305201356297031458301888079844836468546329578440701175807092743467392299527 : Int) * 413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665) * (207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640 : Int) = (-38480865845127976350183102131527906895737289177469878844844250345290462564978736752884414028763017825424093095688195854648093093671064117979955964944541744263 : Int) * 413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665 * 538861968540352519326887963739748941802536428114685871546791579894844780388493424684625736767026933675015851434196393172580726444610005567606413808698916864 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082F04LogY) * q11EdgeS005G017082F04LogP6) / ((1 : Rat) - (q11EdgeS005G017082F04LogY ^ 2))))) = N3.frac (-38480865845127976350183102131527906895737289177469878844844250345290462564978736752884414028763017825424093095688195854648093093671064117979955964944541744263) (207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G017082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3957020910034860991303479500576083042029886719210702143583579220953278359404944772788637326341731442735311561625778415135261148093697588797158609702092800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-38480865845127976350183102131527906895737289177469878844844250345290462564978736752884414028763017825424093095688195854648093093671064117979955964944541744263 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640) * (3957020910034860991303479500576083042029886719210702143583579220953278359404944772788637326341731442735311561625778415135261148093697588797158609702092800000000000000000000 : Int) = (12980025167445603747708936754374554477945401424330086496047906228479558725052816984971108830341192406448803456030645853790020004600275418199660239881731116158795784787942613 : Int) * 207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082F04LogY) * q11EdgeS005G017082F04LogP6) / ((1 : Rat) - (q11EdgeS005G017082F04LogY ^ 2))))) + ((q11EdgeS005G017082F04LogK : Rat) * L2.lo)) = N3.frac (12980025167445603747708936754374554477945401424330086496047906228479558725052816984971108830341192406448803456030645853790020004600275418199660239881731116158795784787942613) (3957020910034860991303479500576083042029886719210702143583579220953278359404944772788637326341731442735311561625778415135261148093697588797158609702092800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (538861968540352519326887963739748941802536428114685871546791579894844780388493424684625736767026933675015851434196393172580726444610005567606413808698916864 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-76635479274080555272034554192689634696260274439594724785597462780907984648721441882712313156221839910532643492411020749982275992779048 : Int) * 538861968540352519326887963739748941802536428114685871546791579894844780388493424684625736767026933675015851434196393172580726444610005567606413808698916864 + (39325907192154469677355908143254205298216461303208772665644909593068305201356297031458301888079844836468546329578440701175807092743467392299527 : Int) * 413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665) * (207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640 : Int) = (-38480865845097695401645143189876342846466983439390252169640779590337915984592074157879369680048794932970271615164115073974317694331158746518543495052471108473 : Int) * 413164791414380586772414632144010859677363877984047424388175915902940625112791062561344016403199898601108986854762932635499003159654665 * 538861968540352519326887963739748941802536428114685871546791579894844780388493424684625736767026933675015851434196393172580726444610005567606413808698916864 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082F04LogY) * q11EdgeS005G017082F04LogP6) / ((1 : Rat) - (q11EdgeS005G017082F04LogY ^ 2))))) = N3.frac (-38480865845097695401645143189876342846466983439390252169640779590337915984592074157879369680048794932970271615164115073974317694331158746518543495052471108473) (207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (913366600882 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-38480865845097695401645143189876342846466983439390252169640779590337915984592074157879369680048794932970271615164115073974317694331158746518543495052471108473 : Int) * 913366600882 + (1 : Int) * 207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640) * (207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640 : Int) = (-38480865844870555655471264635727887033345652622803612429809327673863004193501133192107947737651090927305371632541103330246586405050836275195494861090380120953 : Int) * 207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640 * 913366600882 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082F04LogY) * q11EdgeS005G017082F04LogP6) / ((1 : Rat) - (q11EdgeS005G017082F04LogY ^ 2))))) + ((q11EdgeS005G017082F04LogUp - q11EdgeS005G017082F04LogDown) / q11EdgeS005G017082F04LogDown)) = N3.frac (-38480865844870555655471264635727887033345652622803612429809327673863004193501133192107947737651090927305371632541103330246586405050836275195494861090380120953) (207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G017082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3957020910034860991303479500576083042029886719210702143583579220953278359404944772788637326341731442735311561625778415135261148093697588797158609702092800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-38480865844870555655471264635727887033345652622803612429809327673863004193501133192107947737651090927305371632541103330246586405050836275195494861090380120953 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640) * (3957020910034860991303479500576083042029886719210702143583579220953278359404944772788637326341731442735311561625778415135261148093697588797158609702092800000000000000000000 : Int) = (12980025167450513657829884530887467198856349145522737922897363116593500464596830530046983969450990394208138516272795576303713093181952967555008426417757801568868919145046827 : Int) * 207461857888035719940851866039803342593976524824154060545514758259515240449569968503580908655305369464881102802165611371443579681174852143528469316349082992640 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082F04LogY) * q11EdgeS005G017082F04LogP6) / ((1 : Rat) - (q11EdgeS005G017082F04LogY ^ 2))))) + ((q11EdgeS005G017082F04LogUp - q11EdgeS005G017082F04LogDown) / q11EdgeS005G017082F04LogDown)) + ((q11EdgeS005G017082F04LogK : Rat) * L2.hi)) = N3.frac (12980025167450513657829884530887467198856349145522737922897363116593500464596830530046983969450990394208138516272795576303713093181952967555008426417757801568868919145046827) (3957020910034860991303479500576083042029886719210702143583579220953278359404944772788637326341731442735311561625778415135261148093697588797158609702092800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3957020910034860991303479500576083042029886719210702143583579220953278359404944772788637326341731442735311561625778415135261148093697588797158609702092800000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3606675053002 : Int) * 3957020910034860991303479500576083042029886719210702143583579220953278359404944772788637326341731442735311561625778415135261148093697588797158609702092800000000000000000000 ≤ (12980025167445603747708936754374554477945401424330086496047906228479558725052816984971108830341192406448803456030645853790020004600275418199660239881731116158795784787942613 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (12980025167445603747708936754374554477945401424330086496047906228479558725052816984971108830341192406448803456030645853790020004600275418199660239881731116158795784787942613 : Int) * 1099511627776 < ((3606675053002 : Int)+1) * 3957020910034860991303479500576083042029886719210702143583579220953278359404944772788637326341731442735311561625778415135261148093697588797158609702092800000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082F04LogY) * q11EdgeS005G017082F04LogP6) / ((1 : Rat) - (q11EdgeS005G017082F04LogY ^ 2))))) + ((q11EdgeS005G017082F04LogK : Rat) * L2.lo))) = N3.frac (3606675053002) 1099511627776 := root129_rdn_cert (3606675053002 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3957020910034860991303479500576083042029886719210702143583579220953278359404944772788637326341731442735311561625778415135261148093697588797158609702092800000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3606675053004 : Int)-1) * 3957020910034860991303479500576083042029886719210702143583579220953278359404944772788637326341731442735311561625778415135261148093697588797158609702092800000000000000000000 < (12980025167450513657829884530887467198856349145522737922897363116593500464596830530046983969450990394208138516272795576303713093181952967555008426417757801568868919145046827 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (12980025167450513657829884530887467198856349145522737922897363116593500464596830530046983969450990394208138516272795576303713093181952967555008426417757801568868919145046827 : Int) * 1099511627776 ≤ (3606675053004 : Int) * 3957020910034860991303479500576083042029886719210702143583579220953278359404944772788637326341731442735311561625778415135261148093697588797158609702092800000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082F04LogY) * q11EdgeS005G017082F04LogP6) / ((1 : Rat) - (q11EdgeS005G017082F04LogY ^ 2))))) + ((q11EdgeS005G017082F04LogUp - q11EdgeS005G017082F04LogDown) / q11EdgeS005G017082F04LogDown)) + ((q11EdgeS005G017082F04LogK : Rat) * L2.hi))) = N3.frac (3606675053004) 1099511627776 := root129_rup_cert (3606675053004 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G017082F04LogPositive.lo = N3.frac (1803337526501) (549755813888) := by simp only [q11EdgeS005G017082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G017082F04LogPositive.hi = N3.frac (901668763251) (274877906944) := by simp only [q11EdgeS005G017082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3606675053002 : Int) * 549755813888 = (1803337526501 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082F04LogY) * q11EdgeS005G017082F04LogP6) / ((1 : Rat) - (q11EdgeS005G017082F04LogY ^ 2))))) + ((q11EdgeS005G017082F04LogK : Rat) * L2.lo))) = q11EdgeS005G017082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3606675053004 : Int) * 274877906944 = (901668763251 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G017082F04LogY * q11EdgeS005G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082F04LogY) * q11EdgeS005G017082F04LogP6) / ((1 : Rat) - (q11EdgeS005G017082F04LogY ^ 2))))) + ((q11EdgeS005G017082F04LogUp - q11EdgeS005G017082F04LogDown) / q11EdgeS005G017082F04LogDown)) + ((q11EdgeS005G017082F04LogK : Rat) * L2.hi))) = q11EdgeS005G017082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G017082F04LogValue : QI := ⟨((1803337526501 : Rat) / 549755813888), ((901668763251 : Rat) / 274877906944)⟩
theorem q11EdgeS005G017082F04LogValue_exact : logI q11EdgeS005G017082F04LogArgument = q11EdgeS005G017082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082F04LogArgument q11EdgeS005G017082F04LogK q11EdgeS005G017082F04LogPositive q11EdgeS005G017082F04LogValue q11EdgeS005G017082F04LogK_exact q11EdgeS005G017082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F04LogArgument = N3.frac (548449096217607987688948153518935620133988761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20631986582389615662979396202888244025000000 < (548449096217607987688948153518935620133988761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082F04LogPositive.lo = N3.frac (1803337526501) (549755813888) := by simp only [q11EdgeS005G017082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082F04LogPositive.hi = N3.frac (901668763251) (274877906944) := by simp only [q11EdgeS005G017082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082F04LogValue.lo = N3.frac (1803337526501) (549755813888) := by simp only [q11EdgeS005G017082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082F04LogValue.hi = N3.frac (901668763251) (274877906944) := by simp only [q11EdgeS005G017082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1803337526501 : Int) * 549755813888 = (1803337526501 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082F04LogPositive.lo = q11EdgeS005G017082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (901668763251 : Int) * 274877906944 = (901668763251 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082F04LogPositive.hi = q11EdgeS005G017082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082F04AtanMagnitude : Rat := ((22953605836954920138181 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082F04AtanReduced : Rat := ((4645543595675000000000 : Rat) / 22953605836954920138181)
def q11EdgeS005G017082F04AtanRatio : Rat := ((-4371431454254920138181 : Rat) / 96459966943494680552724)
def q11EdgeS005G017082F04AtanDown : Rat := ((-12457084183 : Rat) / 274877906944)
def q11EdgeS005G017082F04AtanUp : Rat := ((-49828336731 : Rat) / 1099511627776)
def q11EdgeS005G017082F04AtanIndex : Nat := 1
theorem q11EdgeS005G017082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082F04AtanArgument = q11EdgeS005G017082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082F04AtanArgument = N3.frac (22953605836954920138181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4645543595675000000000 ≤ (22953605836954920138181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G017082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082F04AtanMagnitude = N3.frac (22953605836954920138181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (22953605836954920138181 : Int) * 4645543595675000000000 = (22953605836954920138181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082F04AtanArgument = q11EdgeS005G017082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082F04AtanMagnitude = q11EdgeS005G017082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G017082F04AtanMagnitude = N3.frac (22953605836954920138181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4645543595675000000000 < (22953605836954920138181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G017082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (22953605836954920138181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (22953605836954920138181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4645543595675000000000 * (22953605836954920138181 : Int) = (4645543595675000000000 : Int) * 1 * (22953605836954920138181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G017082F04AtanMagnitude) = N3.frac (4645543595675000000000) (22953605836954920138181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G017082F04AtanReduced = N3.frac (4645543595675000000000) (22953605836954920138181) := by simp only [q11EdgeS005G017082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (22953605836954920138181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (22953605836954920138181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4645543595675000000000 : Int) * 22953605836954920138181 = (4645543595675000000000 : Int) * 22953605836954920138181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G017082F04AtanMagnitude) = q11EdgeS005G017082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G017082F04AtanIndex_exact : atIdx q11EdgeS005G017082F04AtanReduced = q11EdgeS005G017082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G017082F04AtanReduced = N3.frac (4645543595675000000000) (22953605836954920138181) := by simp only [q11EdgeS005G017082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (22953605836954920138181 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 22953605836954920138181 ≤ (4645543595675000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (22953605836954920138181 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (4645543595675000000000 : Int) * 8 < (3 : Int) * 22953605836954920138181 := by decide +kernel
  have hBridge25 : q11EdgeS005G017082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G017082F04AtanIndex]
theorem q11EdgeS005G017082F04AtanRatio_exact : (q11EdgeS005G017082F04AtanReduced - (q11EdgeS005G017082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082F04AtanReduced * ((q11EdgeS005G017082F04AtanIndex : Rat) / 4)) = q11EdgeS005G017082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G017082F04AtanReduced = N3.frac (4645543595675000000000) (22953605836954920138181) := by simp only [q11EdgeS005G017082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G017082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G017082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G017082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22953605836954920138181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (91814423347819680552724 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4645543595675000000000 : Int) * 4 - (1 : Int) * 22953605836954920138181) * (91814423347819680552724 : Int) = (-4371431454254920138181 : Int) * 22953605836954920138181 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082F04AtanReduced - ((q11EdgeS005G017082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4371431454254920138181) (91814423347819680552724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22953605836954920138181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22953605836954920138181 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4645543595675000000000 : Int) * (1 : Int) * (22953605836954920138181 : Int) = (1161385898918750000000 : Int) * 22953605836954920138181 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082F04AtanReduced * ((q11EdgeS005G017082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1161385898918750000000) (22953605836954920138181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (22953605836954920138181 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22953605836954920138181 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 22953605836954920138181 + (1161385898918750000000 : Int) * 1) * (22953605836954920138181 : Int) = (24114991735873670138181 : Int) * 1 * 22953605836954920138181 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082F04AtanReduced * ((q11EdgeS005G017082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (24114991735873670138181) (22953605836954920138181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (91814423347819680552724 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (22953605836954920138181 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (96459966943494680552724 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24114991735873670138181 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-4371431454254920138181 : Int) * 22953605836954920138181 * (96459966943494680552724 : Int) = (-4371431454254920138181 : Int) * 91814423347819680552724 * (24114991735873670138181 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082F04AtanReduced - ((q11EdgeS005G017082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082F04AtanReduced * ((q11EdgeS005G017082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4371431454254920138181) (96459966943494680552724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082F04AtanRatio = N3.frac (-4371431454254920138181) (96459966943494680552724) := by simp only [q11EdgeS005G017082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (96459966943494680552724 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (96459966943494680552724 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-4371431454254920138181 : Int) * 96459966943494680552724 = (-4371431454254920138181 : Int) * 96459966943494680552724 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082F04AtanReduced - ((q11EdgeS005G017082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082F04AtanReduced * ((q11EdgeS005G017082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082F04AtanDown_exact : rdn q11EdgeS005G017082F04AtanRatio = q11EdgeS005G017082F04AtanDown := by
  have hBridge1 : q11EdgeS005G017082F04AtanRatio = N3.frac (-4371431454254920138181) (96459966943494680552724) := by simp only [q11EdgeS005G017082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (96459966943494680552724 : Nat) := by decide +kernel
  have hInt3 : (-49828336732 : Int) * 96459966943494680552724 ≤ (-4371431454254920138181 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4371431454254920138181 : Int) * 1099511627776 < ((-49828336732 : Int)+1) * 96459966943494680552724 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082F04AtanRatio) = N3.frac (-49828336732) 1099511627776 := root129_rdn_cert (-49828336732 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-49828336732 : Int) * 274877906944 = (-12457084183 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082F04AtanRatio) = q11EdgeS005G017082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082F04AtanUp_exact : rup q11EdgeS005G017082F04AtanRatio = q11EdgeS005G017082F04AtanUp := by
  have hBridge1 : q11EdgeS005G017082F04AtanRatio = N3.frac (-4371431454254920138181) (96459966943494680552724) := by simp only [q11EdgeS005G017082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (96459966943494680552724 : Nat) := by decide +kernel
  have hInt3 : ((-49828336731 : Int)-1) * 96459966943494680552724 < (-4371431454254920138181 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4371431454254920138181 : Int) * 1099511627776 ≤ (-49828336731 : Int) * 96459966943494680552724 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082F04AtanRatio) = N3.frac (-49828336731) 1099511627776 := root129_rup_cert (-49828336731 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082F04AtanUp = N3.frac (-49828336731) (1099511627776) := by simp only [q11EdgeS005G017082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-49828336731 : Int) * 1099511627776 = (-49828336731 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082F04AtanRatio) = q11EdgeS005G017082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082F04AtanH0 : Rat := ((8527162532611750480197016204607904511854654584598503632071228437981026707337383080568361388115098483066020229626664533 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G017082F04AtanH1 : Rat := ((37598104848948123292593984126212952204750605118143443737492958607066749825756712814457660461563 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G017082F04AtanH2 : Rat := ((298494059954438053302424524808218224479663210704597136107300594396560053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G017082F04AtanH3 : Rat := ((564288779177972857647379620417603868960611333919 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G017082F04AtanH4 : Rat := ((829739890467976418613095 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G017082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082F04AtanP1 : Rat := ((155178946342348777489 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G017082F04AtanP2 : Rat := ((24080505387921561027465778636212833145121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G017082F04AtanP3 : Rat := ((3736787453488920551789040704214240947024698914511313274981169 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G017082F04AtanP4 : Rat := ((579870739737719330342527149542289065265139652079200984358639396817574096646104641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G017082F04AtanP5 : Rat := ((89983730407257640977229487286124712847764129152630210813109401591332510830333502333555844920319226449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G017082F04AtanP6 : Rat := ((13963580472552211576117291318789819622875759814336250624165778082390054055789773981875263268927163754672900544437304606561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G017082F04AtanH6_exact : hsum (-q11EdgeS005G017082F04AtanDown ^ 2) 6 0 = q11EdgeS005G017082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge8 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (-155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082F04AtanH5_exact : hsum (-q11EdgeS005G017082F04AtanDown ^ 2) 5 1 = q11EdgeS005G017082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge8 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (-155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-155178946342348777489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH6)) = q11EdgeS005G017082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F04AtanDown ^ 2) 5 0 q11EdgeS005G017082F04AtanH6 q11EdgeS005G017082F04AtanH5 q11EdgeS005G017082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b0136e964d8bdd4c : q11EdgeS005G017082F04AtanH4 = N3.frac (829739890467976418613095) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanH4_exact : hsum (-q11EdgeS005G017082F04AtanDown ^ 2) 4 2 = q11EdgeS005G017082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge8 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (-155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F04AtanH4 = N3.frac (829739890467976418613095) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b0136e964d8bdd4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-155178946342348777489 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-155178946342348777489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH5) = N3.frac (-155178946342348777489) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-155178946342348777489 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829739890467976418613095 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH5)) = N3.frac (829739890467976418613095) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829739890467976418613095 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829739890467976418613095 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH5)) = q11EdgeS005G017082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F04AtanDown ^ 2) 4 1 q11EdgeS005G017082F04AtanH5 q11EdgeS005G017082F04AtanH4 q11EdgeS005G017082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7fca5c98b962c185 : q11EdgeS005G017082F04AtanH3 = N3.frac (564288779177972857647379620417603868960611333919) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanH3_exact : hsum (-q11EdgeS005G017082F04AtanDown ^ 2) 3 3 = q11EdgeS005G017082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge8 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (-155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F04AtanH3 = N3.frac (564288779177972857647379620417603868960611333919) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7fca5c98b962c185
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F04AtanH4 = N3.frac (829739890467976418613095) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b0136e964d8bdd4c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-155178946342348777489 : Int) * (829739890467976418613095 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-128758161941036464528803354913743578136618455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH4) = N3.frac (-128758161941036464528803354913743578136618455) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-128758161941036464528803354913743578136618455 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564288779177972857647379620417603868960611333919 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH4)) = N3.frac (564288779177972857647379620417603868960611333919) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564288779177972857647379620417603868960611333919 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564288779177972857647379620417603868960611333919 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH4)) = q11EdgeS005G017082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F04AtanDown ^ 2) 3 2 q11EdgeS005G017082F04AtanH4 q11EdgeS005G017082F04AtanH3 q11EdgeS005G017082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fd1bd27e63ad497d : q11EdgeS005G017082F04AtanH2 = N3.frac (298494059954438053302424524808218224479663210704597136107300594396560053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanH2_exact : hsum (-q11EdgeS005G017082F04AtanDown ^ 2) 2 4 = q11EdgeS005G017082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge8 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (-155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F04AtanH2 = N3.frac (298494059954438053302424524808218224479663210704597136107300594396560053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fd1bd27e63ad497d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F04AtanH3 = N3.frac (564288779177972857647379620417603868960611333919) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7fca5c98b962c185
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-155178946342348777489 : Int) * (564288779177972857647379620417603868960611333919 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-87565738185648148168667695331088085925089330506546312635247209349391 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH3) = N3.frac (-87565738185648148168667695331088085925089330506546312635247209349391) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-87565738185648148168667695331088085925089330506546312635247209349391 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298494059954438053302424524808218224479663210704597136107300594396560053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH3)) = N3.frac (298494059954438053302424524808218224479663210704597136107300594396560053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298494059954438053302424524808218224479663210704597136107300594396560053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298494059954438053302424524808218224479663210704597136107300594396560053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH3)) = q11EdgeS005G017082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F04AtanDown ^ 2) 2 3 q11EdgeS005G017082F04AtanH3 q11EdgeS005G017082F04AtanH2 q11EdgeS005G017082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3e42f181cedb78f4 : q11EdgeS005G017082F04AtanH1 = N3.frac (37598104848948123292593984126212952204750605118143443737492958607066749825756712814457660461563) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanH1_exact : hsum (-q11EdgeS005G017082F04AtanDown ^ 2) 1 5 = q11EdgeS005G017082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge8 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (-155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F04AtanH1 = N3.frac (37598104848948123292593984126212952204750605118143443737492958607066749825756712814457660461563) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3e42f181cedb78f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F04AtanH2 = N3.frac (298494059954438053302424524808218224479663210704597136107300594396560053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fd1bd27e63ad497d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-155178946342348777489 : Int) * (298494059954438053302424524808218224479663210704597136107300594396560053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-46319993713179581646892195592356211480530796803058174262916897002216593869749515811523046917 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH2) = N3.frac (-46319993713179581646892195592356211480530796803058174262916897002216593869749515811523046917) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-46319993713179581646892195592356211480530796803058174262916897002216593869749515811523046917 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37598104848948123292593984126212952204750605118143443737492958607066749825756712814457660461563 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH2)) = N3.frac (37598104848948123292593984126212952204750605118143443737492958607066749825756712814457660461563) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37598104848948123292593984126212952204750605118143443737492958607066749825756712814457660461563 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37598104848948123292593984126212952204750605118143443737492958607066749825756712814457660461563 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH2)) = q11EdgeS005G017082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F04AtanDown ^ 2) 1 4 q11EdgeS005G017082F04AtanH2 q11EdgeS005G017082F04AtanH1 q11EdgeS005G017082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d2d4bbfe68d6cca2 : q11EdgeS005G017082F04AtanH0 = N3.frac (8527162532611750480197016204607904511854654584598503632071228437981026707337383080568361388115098483066020229626664533) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanH0_exact : hsum (-q11EdgeS005G017082F04AtanDown ^ 2) 0 6 = q11EdgeS005G017082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge8 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (-155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F04AtanH0 = N3.frac (8527162532611750480197016204607904511854654584598503632071228437981026707337383080568361388115098483066020229626664533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d2d4bbfe68d6cca2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F04AtanH1 = N3.frac (37598104848948123292593984126212952204750605118143443737492958607066749825756712814457660461563) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3e42f181cedb78f4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-155178946342348777489 : Int) * (37598104848948123292593984126212952204750605118143443737492958607066749825756712814457660461563 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5834434294928924212163417079446852807926451161669661956323852375937413802481592466040647708416060396165144524155307 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH1) = N3.frac (-5834434294928924212163417079446852807926451161669661956323852375937413802481592466040647708416060396165144524155307) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5834434294928924212163417079446852807926451161669661956323852375937413802481592466040647708416060396165144524155307 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527162532611750480197016204607904511854654584598503632071228437981026707337383080568361388115098483066020229626664533 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH1)) = N3.frac (8527162532611750480197016204607904511854654584598503632071228437981026707337383080568361388115098483066020229626664533) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527162532611750480197016204607904511854654584598503632071228437981026707337383080568361388115098483066020229626664533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527162532611750480197016204607904511854654584598503632071228437981026707337383080568361388115098483066020229626664533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082F04AtanDown ^ 2)) * q11EdgeS005G017082F04AtanH1)) = q11EdgeS005G017082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F04AtanDown ^ 2) 0 5 q11EdgeS005G017082F04AtanH1 q11EdgeS005G017082F04AtanH0 q11EdgeS005G017082F04AtanH1_exact hBridge33
theorem q11EdgeS005G017082F04AtanP0_exact : (q11EdgeS005G017082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G017082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fb9ee264313c4049 : q11EdgeS005G017082F04AtanP1 = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanP1_exact : (q11EdgeS005G017082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G017082F04AtanP1 = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fb9ee264313c4049
  have hBridge2 : q11EdgeS005G017082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge10 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (155178946342348777489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F04AtanP0 * (q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155178946342348777489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (155178946342348777489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F04AtanP0 * (q11EdgeS005G017082F04AtanDown ^ 2)) = q11EdgeS005G017082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F04AtanDown ^ 2) 0 q11EdgeS005G017082F04AtanP0 q11EdgeS005G017082F04AtanP1 q11EdgeS005G017082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f0b854ba45cc1eb9 : q11EdgeS005G017082F04AtanP2 = N3.frac (24080505387921561027465778636212833145121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanP2_exact : (q11EdgeS005G017082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G017082F04AtanP2 = N3.frac (24080505387921561027465778636212833145121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f0b854ba45cc1eb9
  have hBridge2 : q11EdgeS005G017082F04AtanP1 = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fb9ee264313c4049
  have hBridge3 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge10 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155178946342348777489 : Int) * (155178946342348777489 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (24080505387921561027465778636212833145121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F04AtanP1 * (q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (24080505387921561027465778636212833145121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24080505387921561027465778636212833145121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (24080505387921561027465778636212833145121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F04AtanP1 * (q11EdgeS005G017082F04AtanDown ^ 2)) = q11EdgeS005G017082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F04AtanDown ^ 2) 1 q11EdgeS005G017082F04AtanP1 q11EdgeS005G017082F04AtanP2 q11EdgeS005G017082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_43551578299f05b9 : q11EdgeS005G017082F04AtanP3 = N3.frac (3736787453488920551789040704214240947024698914511313274981169) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanP3_exact : (q11EdgeS005G017082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G017082F04AtanP3 = N3.frac (3736787453488920551789040704214240947024698914511313274981169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_43551578299f05b9
  have hBridge2 : q11EdgeS005G017082F04AtanP2 = N3.frac (24080505387921561027465778636212833145121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f0b854ba45cc1eb9
  have hBridge3 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge10 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24080505387921561027465778636212833145121 : Int) * (155178946342348777489 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3736787453488920551789040704214240947024698914511313274981169 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F04AtanP2 * (q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (3736787453488920551789040704214240947024698914511313274981169) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3736787453488920551789040704214240947024698914511313274981169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3736787453488920551789040704214240947024698914511313274981169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F04AtanP2 * (q11EdgeS005G017082F04AtanDown ^ 2)) = q11EdgeS005G017082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F04AtanDown ^ 2) 2 q11EdgeS005G017082F04AtanP2 q11EdgeS005G017082F04AtanP3 q11EdgeS005G017082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f9626668942ba0dc : q11EdgeS005G017082F04AtanP4 = N3.frac (579870739737719330342527149542289065265139652079200984358639396817574096646104641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanP4_exact : (q11EdgeS005G017082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G017082F04AtanP4 = N3.frac (579870739737719330342527149542289065265139652079200984358639396817574096646104641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f9626668942ba0dc
  have hBridge2 : q11EdgeS005G017082F04AtanP3 = N3.frac (3736787453488920551789040704214240947024698914511313274981169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_43551578299f05b9
  have hBridge3 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge10 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3736787453488920551789040704214240947024698914511313274981169 : Int) * (155178946342348777489 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (579870739737719330342527149542289065265139652079200984358639396817574096646104641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F04AtanP3 * (q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (579870739737719330342527149542289065265139652079200984358639396817574096646104641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (579870739737719330342527149542289065265139652079200984358639396817574096646104641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (579870739737719330342527149542289065265139652079200984358639396817574096646104641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F04AtanP3 * (q11EdgeS005G017082F04AtanDown ^ 2)) = q11EdgeS005G017082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F04AtanDown ^ 2) 3 q11EdgeS005G017082F04AtanP3 q11EdgeS005G017082F04AtanP4 q11EdgeS005G017082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_11b6246ffeda7873 : q11EdgeS005G017082F04AtanP5 = N3.frac (89983730407257640977229487286124712847764129152630210813109401591332510830333502333555844920319226449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanP5_exact : (q11EdgeS005G017082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G017082F04AtanP5 = N3.frac (89983730407257640977229487286124712847764129152630210813109401591332510830333502333555844920319226449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_11b6246ffeda7873
  have hBridge2 : q11EdgeS005G017082F04AtanP4 = N3.frac (579870739737719330342527149542289065265139652079200984358639396817574096646104641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f9626668942ba0dc
  have hBridge3 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge10 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (579870739737719330342527149542289065265139652079200984358639396817574096646104641 : Int) * (155178946342348777489 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (89983730407257640977229487286124712847764129152630210813109401591332510830333502333555844920319226449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F04AtanP4 * (q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (89983730407257640977229487286124712847764129152630210813109401591332510830333502333555844920319226449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89983730407257640977229487286124712847764129152630210813109401591332510830333502333555844920319226449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (89983730407257640977229487286124712847764129152630210813109401591332510830333502333555844920319226449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F04AtanP4 * (q11EdgeS005G017082F04AtanDown ^ 2)) = q11EdgeS005G017082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F04AtanDown ^ 2) 4 q11EdgeS005G017082F04AtanP4 q11EdgeS005G017082F04AtanP5 q11EdgeS005G017082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6d6aef19c5d9a378 : q11EdgeS005G017082F04AtanP6 = N3.frac (13963580472552211576117291318789819622875759814336250624165778082390054055789773981875263268927163754672900544437304606561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanP6_exact : (q11EdgeS005G017082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G017082F04AtanP6 = N3.frac (13963580472552211576117291318789819622875759814336250624165778082390054055789773981875263268927163754672900544437304606561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6d6aef19c5d9a378
  have hBridge2 : q11EdgeS005G017082F04AtanP5 = N3.frac (89983730407257640977229487286124712847764129152630210813109401591332510830333502333555844920319226449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_11b6246ffeda7873
  have hBridge3 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12457084183 : Int) * (-12457084183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (155178946342348777489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F04AtanDown ^ 2) = (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanDown) := pow_two q11EdgeS005G017082F04AtanDown
  have hBridge10 : (q11EdgeS005G017082F04AtanDown ^ 2) = N3.frac (155178946342348777489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89983730407257640977229487286124712847764129152630210813109401591332510830333502333555844920319226449 : Int) * (155178946342348777489 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (13963580472552211576117291318789819622875759814336250624165778082390054055789773981875263268927163754672900544437304606561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F04AtanP5 * (q11EdgeS005G017082F04AtanDown ^ 2)) = N3.frac (13963580472552211576117291318789819622875759814336250624165778082390054055789773981875263268927163754672900544437304606561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13963580472552211576117291318789819622875759814336250624165778082390054055789773981875263268927163754672900544437304606561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (13963580472552211576117291318789819622875759814336250624165778082390054055789773981875263268927163754672900544437304606561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F04AtanP5 * (q11EdgeS005G017082F04AtanDown ^ 2)) = q11EdgeS005G017082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F04AtanDown ^ 2) 5 q11EdgeS005G017082F04AtanP5 q11EdgeS005G017082F04AtanP6 q11EdgeS005G017082F04AtanP5_exact hBridge19
def q11EdgeS005G017082F04AtanSeries : QI := ⟨((-104338349651597374712882273345901150304241534500902837648803213149114953505576909013143957375379575326788283159908579222838290223538352103283347833451247 : Rat) / (45045 * 2 ^ 494)), ((-104338349649501984685942656875517019851972307025013294054852795437574039683994643002425157190966979884157122180072580541960313328362015433599834320047377 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G017082F04AtanShifted : QI := ⟨((43875604996715140000213366748361360200572079563518588892571416364307338273675536697758715165710099808925601959112560339009097159075976552254552345112477385535884965441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((43875604996914971965807412885053448700259272626783866632388356218134454452345786195705489984488887718340710081531596699234050307834890775056722334907069192454527437247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G017082F04AtanPositive : QI := ⟨((301255747225952292334374581372298284402083702720435936669419618458245362589180973259030712191424674929459092132343653735793865161867175637617224462622016445822480496193 : Rat) / (4295825958251953125 * 2 ^ 494)), ((301255747226152124301067214723435559386634833652576473598630664588137663341995369047964400056884215513548568914235307251025805842753931745796937062295307790331918600639 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G017082F04AtanValue : QI := ⟨((1507546204133 : Rat) / 1099511627776), ((1507546204135 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ae686c9f9690c1e0 : q11EdgeS005G017082F04AtanSeries.lo = N3.frac (-104338349651597374712882273345901150304241534500902837648803213149114953505576909013143957375379575326788283159908579222838290223538352103283347833451247) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b008adcf0c9f0aee : q11EdgeS005G017082F04AtanSeries.hi = N3.frac (-104338349649501984685942656875517019851972307025013294054852795437574039683994643002425157190966979884157122180072580541960313328362015433599834320047377) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanSeries_exact : atser q11EdgeS005G017082F04AtanRatio = q11EdgeS005G017082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082F04AtanRatio q11EdgeS005G017082F04AtanDown q11EdgeS005G017082F04AtanUp q11EdgeS005G017082F04AtanH0 q11EdgeS005G017082F04AtanP6 q11EdgeS005G017082F04AtanSeries
    q11EdgeS005G017082F04AtanDown_exact q11EdgeS005G017082F04AtanUp_exact q11EdgeS005G017082F04AtanH0_exact q11EdgeS005G017082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F04AtanDown = N3.frac (-12457084183) (274877906944) := by simp only [q11EdgeS005G017082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082F04AtanUp = N3.frac (-49828336731) (1099511627776) := by simp only [q11EdgeS005G017082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082F04AtanH0 = N3.frac (8527162532611750480197016204607904511854654584598503632071228437981026707337383080568361388115098483066020229626664533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d2d4bbfe68d6cca2
  have hBridge7 : q11EdgeS005G017082F04AtanP6 = N3.frac (13963580472552211576117291318789819622875759814336250624165778082390054055789773981875263268927163754672900544437304606561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6d6aef19c5d9a378
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-12457084183 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-12457084183 : Int) * (8527162532611750480197016204607904511854654584598503632071228437981026707337383080568361388115098483066020229626664533 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-106223581510868058586804905286215819011398953620730455000542551304153244250073084817559949298116517496889013947240350749081381539 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanH0) = N3.frac (-106223581510868058586804905286215819011398953620730455000542551304153244250073084817559949298116517496889013947240350749081381539) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G017082F04AtanDown) = N3.frac (12457084183) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12457084183) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12457084183 : Int) * (13963580472552211576117291318789819622875759814336250624165778082390054055789773981875263268927163754672900544437304606561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (173945497442677820466520210240099872725548652557275124293819391720029213214893793042763270746313446987386681710842035849544071124663 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G017082F04AtanDown) * q11EdgeS005G017082F04AtanP6) = N3.frac (173945497442677820466520210240099872725548652557275124293819391720029213214893793042763270746313446987386681710842035849544071124663) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (173945497442677820466520210240099872725548652557275124293819391720029213214893793042763270746313446987386681710842035849544071124663 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (173945497442677820466520210240099872725548652557275124293819391720029213214893793042763270746313446987386681710842035849544071124663 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G017082F04AtanDown) * q11EdgeS005G017082F04AtanP6) / (13 : Rat)) = N3.frac (173945497442677820466520210240099872725548652557275124293819391720029213214893793042763270746313446987386681710842035849544071124663) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-106223581510868058586804905286215819011398953620730455000542551304153244250073084817559949298116517496889013947240350749081381539 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (173945497442677820466520210240099872725548652557275124293819391720029213214893793042763270746313446987386681710842035849544071124663 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-104338349651597374712882273345901150304241534500902837648803213149114953505576909013143957375379575326788283159908579222838290223538352103283347833451247 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanH0) - (((-q11EdgeS005G017082F04AtanDown) * q11EdgeS005G017082F04AtanP6) / (13 : Rat))) = N3.frac (-104338349651597374712882273345901150304241534500902837648803213149114953505576909013143957375379575326788283159908579222838290223538352103283347833451247) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-106223581510868058586804905286215819011398953620730455000542551304153244250073084817559949298116517496889013947240350749081381539 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (173945497442677820466520210240099872725548652557275124293819391720029213214893793042763270746313446987386681710842035849544071124663 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-104338349651597373507439976068143854471256477537010719660751050927198342149408524393341509796165589540438816887956391600248585967403043665942934939536657 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanH0) + (((-q11EdgeS005G017082F04AtanDown) * q11EdgeS005G017082F04AtanP6) / (13 : Rat))) = N3.frac (-104338349651597373507439976068143854471256477537010719660751050927198342149408524393341509796165589540438816887956391600248585967403043665942934939536657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-49828336731 : Int) * 274877906944 - (-12457084183 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G017082F04AtanUp - q11EdgeS005G017082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-104338349651597373507439976068143854471256477537010719660751050927198342149408524393341509796165589540438816887956391600248585967403043665942934939536657 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-104338349649501984685942656875517019851972307025013294054852795437574039683994643002425157190966979884157122180072580541960313328362015433599834320047377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanH0) + (((-q11EdgeS005G017082F04AtanDown) * q11EdgeS005G017082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G017082F04AtanUp - q11EdgeS005G017082F04AtanDown)) = N3.frac (-104338349649501984685942656875517019851972307025013294054852795437574039683994643002425157190966979884157122180072580541960313328362015433599834320047377) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G017082F04AtanSeries.lo = N3.frac (-104338349651597374712882273345901150304241534500902837648803213149114953505576909013143957375379575326788283159908579222838290223538352103283347833451247) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae686c9f9690c1e0
  have hBridge53 : q11EdgeS005G017082F04AtanSeries.hi = N3.frac (-104338349649501984685942656875517019851972307025013294054852795437574039683994643002425157190966979884157122180072580541960313328362015433599834320047377) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b008adcf0c9f0aee
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-104338349651597374712882273345901150304241534500902837648803213149114953505576909013143957375379575326788283159908579222838290223538352103283347833451247 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-104338349651597374712882273345901150304241534500902837648803213149114953505576909013143957375379575326788283159908579222838290223538352103283347833451247 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanH0) - (((-q11EdgeS005G017082F04AtanDown) * q11EdgeS005G017082F04AtanP6) / (13 : Rat))) = q11EdgeS005G017082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-104338349649501984685942656875517019851972307025013294054852795437574039683994643002425157190966979884157122180072580541960313328362015433599834320047377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-104338349649501984685942656875517019851972307025013294054852795437574039683994643002425157190966979884157122180072580541960313328362015433599834320047377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G017082F04AtanDown * q11EdgeS005G017082F04AtanH0) + (((-q11EdgeS005G017082F04AtanDown) * q11EdgeS005G017082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G017082F04AtanUp - q11EdgeS005G017082F04AtanDown)) = q11EdgeS005G017082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_461c1f4b69a1d1e6 : q11EdgeS005G017082F04AtanShifted.lo = N3.frac (43875604996715140000213366748361360200572079563518588892571416364307338273675536697758715165710099808925601959112560339009097159075976552254552345112477385535884965441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a98287dd54de09ac : q11EdgeS005G017082F04AtanShifted.hi = N3.frac (43875604996914971965807412885053448700259272626783866632388356218134454452345786195705489984488887718340710081531596699234050307834890775056722334907069192454527437247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanShifted_exact : atanS q11EdgeS005G017082F04AtanReduced = q11EdgeS005G017082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082F04AtanReduced q11EdgeS005G017082F04AtanRatio q11EdgeS005G017082F04AtanIndex q11EdgeS005G017082F04AtanSeries q11EdgeS005G017082F04AtanShifted
    q11EdgeS005G017082F04AtanIndex_exact q11EdgeS005G017082F04AtanRatio_exact q11EdgeS005G017082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082F04AtanSeries.lo = N3.frac (-104338349651597374712882273345901150304241534500902837648803213149114953505576909013143957375379575326788283159908579222838290223538352103283347833451247) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae686c9f9690c1e0
  have hBridge9 : q11EdgeS005G017082F04AtanSeries.hi = N3.frac (-104338349649501984685942656875517019851972307025013294054852795437574039683994643002425157190966979884157122180072580541960313328362015433599834320047377) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b008adcf0c9f0aee
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-104338349651597374712882273345901150304241534500902837648803213149114953505576909013143957375379575326788283159908579222838290223538352103283347833451247 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (43875604996715140000213366748361360200572079563518588892571416364307338273675536697758715165710099808925601959112560339009097159075976552254552345112477385535884965441 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G017082F04AtanSeries.lo) = N3.frac (43875604996715140000213366748361360200572079563518588892571416364307338273675536697758715165710099808925601959112560339009097159075976552254552345112477385535884965441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-104338349649501984685942656875517019851972307025013294054852795437574039683994643002425157190966979884157122180072580541960313328362015433599834320047377 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (43875604996914971965807412885053448700259272626783866632388356218134454452345786195705489984488887718340710081531596699234050307834890775056722334907069192454527437247 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G017082F04AtanSeries.hi) = N3.frac (43875604996914971965807412885053448700259272626783866632388356218134454452345786195705489984488887718340710081531596699234050307834890775056722334907069192454527437247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082F04AtanShifted.lo = N3.frac (43875604996715140000213366748361360200572079563518588892571416364307338273675536697758715165710099808925601959112560339009097159075976552254552345112477385535884965441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_461c1f4b69a1d1e6
  have hBridge21 : q11EdgeS005G017082F04AtanShifted.hi = N3.frac (43875604996914971965807412885053448700259272626783866632388356218134454452345786195705489984488887718340710081531596699234050307834890775056722334907069192454527437247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a98287dd54de09ac
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (43875604996715140000213366748361360200572079563518588892571416364307338273675536697758715165710099808925601959112560339009097159075976552254552345112477385535884965441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (43875604996715140000213366748361360200572079563518588892571416364307338273675536697758715165710099808925601959112560339009097159075976552254552345112477385535884965441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G017082F04AtanSeries.lo) = q11EdgeS005G017082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (43875604996914971965807412885053448700259272626783866632388356218134454452345786195705489984488887718340710081531596699234050307834890775056722334907069192454527437247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (43875604996914971965807412885053448700259272626783866632388356218134454452345786195705489984488887718340710081531596699234050307834890775056722334907069192454527437247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G017082F04AtanSeries.hi) = q11EdgeS005G017082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8e2f0d30fa24a2e6 : q11EdgeS005G017082F04AtanPositive.lo = N3.frac (301255747225952292334374581372298284402083702720435936669419618458245362589180973259030712191424674929459092132343653735793865161867175637617224462622016445822480496193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0356192aa2cefe55 : q11EdgeS005G017082F04AtanPositive.hi = N3.frac (301255747226152124301067214723435559386634833652576473598630664588137663341995369047964400056884215513548568914235307251025805842753931745796937062295307790331918600639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G017082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F04AtanPositive_exact : atanP q11EdgeS005G017082F04AtanMagnitude = q11EdgeS005G017082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082F04AtanMagnitude q11EdgeS005G017082F04AtanReduced q11EdgeS005G017082F04AtanShifted q11EdgeS005G017082F04AtanPositive
    q11EdgeS005G017082F04AtanReduced_exact q11EdgeS005G017082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F04AtanMagnitude = N3.frac (22953605836954920138181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4645543595675000000000 < (22953605836954920138181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G017082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G017082F04AtanShifted.lo = N3.frac (43875604996715140000213366748361360200572079563518588892571416364307338273675536697758715165710099808925601959112560339009097159075976552254552345112477385535884965441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_461c1f4b69a1d1e6
  have hBridge24 : q11EdgeS005G017082F04AtanShifted.hi = N3.frac (43875604996914971965807412885053448700259272626783866632388356218134454452345786195705489984488887718340710081531596699234050307834890775056722334907069192454527437247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a98287dd54de09ac
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (43875604996914971965807412885053448700259272626783866632388356218134454452345786195705489984488887718340710081531596699234050307834890775056722334907069192454527437247 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (301255747225952292334374581372298284402083702720435936669419618458245362589180973259030712191424674929459092132343653735793865161867175637617224462622016445822480496193 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082F04AtanShifted.hi) = N3.frac (301255747225952292334374581372298284402083702720435936669419618458245362589180973259030712191424674929459092132343653735793865161867175637617224462622016445822480496193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (43875604996715140000213366748361360200572079563518588892571416364307338273675536697758715165710099808925601959112560339009097159075976552254552345112477385535884965441 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (301255747226152124301067214723435559386634833652576473598630664588137663341995369047964400056884215513548568914235307251025805842753931745796937062295307790331918600639 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082F04AtanShifted.lo) = N3.frac (301255747226152124301067214723435559386634833652576473598630664588137663341995369047964400056884215513548568914235307251025805842753931745796937062295307790331918600639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G017082F04AtanPositive.lo = N3.frac (301255747225952292334374581372298284402083702720435936669419618458245362589180973259030712191424674929459092132343653735793865161867175637617224462622016445822480496193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8e2f0d30fa24a2e6
  have hBridge46 : q11EdgeS005G017082F04AtanPositive.hi = N3.frac (301255747226152124301067214723435559386634833652576473598630664588137663341995369047964400056884215513548568914235307251025805842753931745796937062295307790331918600639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0356192aa2cefe55
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (301255747225952292334374581372298284402083702720435936669419618458245362589180973259030712191424674929459092132343653735793865161867175637617224462622016445822480496193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (301255747225952292334374581372298284402083702720435936669419618458245362589180973259030712191424674929459092132343653735793865161867175637617224462622016445822480496193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082F04AtanShifted.hi) = q11EdgeS005G017082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (301255747226152124301067214723435559386634833652576473598630664588137663341995369047964400056884215513548568914235307251025805842753931745796937062295307790331918600639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (301255747226152124301067214723435559386634833652576473598630664588137663341995369047964400056884215513548568914235307251025805842753931745796937062295307790331918600639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082F04AtanShifted.lo) = q11EdgeS005G017082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G017082F04AtanValue_exact : atanI q11EdgeS005G017082F04AtanArgument = q11EdgeS005G017082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082F04AtanArgument q11EdgeS005G017082F04AtanMagnitude q11EdgeS005G017082F04AtanPositive q11EdgeS005G017082F04AtanValue
    q11EdgeS005G017082F04AtanMagnitude_exact q11EdgeS005G017082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F04AtanArgument = N3.frac (22953605836954920138181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4645543595675000000000 ≤ (22953605836954920138181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G017082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082F04AtanPositive.lo = N3.frac (301255747225952292334374581372298284402083702720435936669419618458245362589180973259030712191424674929459092132343653735793865161867175637617224462622016445822480496193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8e2f0d30fa24a2e6
  have hBridge10 : q11EdgeS005G017082F04AtanPositive.hi = N3.frac (301255747226152124301067214723435559386634833652576473598630664588137663341995369047964400056884215513548568914235307251025805842753931745796937062295307790331918600639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0356192aa2cefe55
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1507546204133 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (301255747225952292334374581372298284402083702720435936669419618458245362589180973259030712191424674929459092132343653735793865161867175637617224462622016445822480496193 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104611246298244203244159147624953135535556982314045060379887328653119919338483170329179302996878535519241779641928294499324915734945201755436631137717645503177601056768 rfl
  have hInt13 : (301255747225952292334374581372298284402083702720435936669419618458245362589180973259030712191424674929459092132343653735793865161867175637617224462622016445822480496193 : Int) * 1099511627776 < ((1507546204133 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 115106196590793093728628426150098702343264272898991854448941929544262689997667364605694428897644895482155726783640082576183606240794705762722495390282354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS005G017082F04AtanPositive.lo) = N3.frac (1507546204133) 1099511627776 := root129_rdn_cert (1507546204133 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1507546204135 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (301255747226152124301067214723435559386634833652576473598630664588137663341995369047964400056884215513548568914235307251025805842753931745796937062295307790331918600639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104611374389103617248262572942640521556281682132485959268766802752443837098731507668423924983709527807694350217223425653087373384191843043914716602781535917718963748863 rfl
  have hInt17 : (301255747226152124301067214723435559386634833652576473598630664588137663341995369047964400056884215513548568914235307251025805842753931745796937062295307790331918600639 : Int) * 1099511627776 ≤ (1507546204135 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115106068499933679724525000832411316322539573080550955560062455444938772237419027266449806910813903193703156208344951422421148591548064474244409925218464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS005G017082F04AtanPositive.hi) = N3.frac (1507546204135) 1099511627776 := root129_rup_cert (1507546204135 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G017082F04AtanValue.lo = N3.frac (1507546204133) (1099511627776) := by simp only [q11EdgeS005G017082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G017082F04AtanValue.hi = N3.frac (1507546204135) (1099511627776) := by simp only [q11EdgeS005G017082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1507546204133 : Int) * 1099511627776 = (1507546204133 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G017082F04AtanPositive.lo) = q11EdgeS005G017082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1507546204135 : Int) * 1099511627776 = (1507546204135 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G017082F04AtanPositive.hi) = q11EdgeS005G017082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G017082F04 : EV := ⟨⟨((637314686543 : Rat) / 137438953472), ((39832167909 : Rat) / 8589934592)⟩, ⟨((1803337526501 : Rat) / 1099511627776), ((901668763251 : Rat) / 549755813888)⟩, ⟨((1507546204133 : Rat) / 1099511627776), ((1507546204135 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G017082F04AtU_exact : edge q11EdgeS005G017082F04U q11EdgeS005G017082Y = q11EdgeS005G017082F04 := by
  refine q11Edge082_exact q11EdgeS005G017082F04U q11EdgeS005G017082Y q11EdgeS005G017082F04LogArgument q11EdgeS005G017082F04AtanArgument q11EdgeS005G017082F04LogValue q11EdgeS005G017082F04AtanValue q11EdgeS005G017082F04
    q11EdgeS005G017082F04LogArgument_exact q11EdgeS005G017082F04AtanArgument_exact q11EdgeS005G017082F04LogValue_exact q11EdgeS005G017082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F04U = N3.frac (22953605836954920138181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (4542244663422437845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 4542244663422437845000 ≤ (22953605836954920138181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G017082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082F04LogValue.lo = N3.frac (1803337526501) (549755813888) := by simp only [q11EdgeS005G017082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082F04LogValue.hi = N3.frac (901668763251) (274877906944) := by simp only [q11EdgeS005G017082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1803337526501 : Int) * (1099511627776 : Int) = (1803337526501 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.lo) = N3.frac (1803337526501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (901668763251 : Int) * (549755813888 : Int) = (901668763251 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.hi) = N3.frac (901668763251) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082F04AtanValue.lo = N3.frac (1507546204133) (1099511627776) := by simp only [q11EdgeS005G017082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082F04AtanValue.hi = N3.frac (1507546204135) (1099511627776) := by simp only [q11EdgeS005G017082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1803337526501 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (703825898725 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.lo) - (1 : Rat)) = N3.frac (703825898725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (22953605836954920138181 : Int) * (703825898725 : Int) * (199770032945458155283125423308800 : Int) = (646213690286968099342633740468769 : Int) * 4542244663422437845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.lo) - (1 : Rat))) = N3.frac (646213690286968099342633740468769) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (1507546204133 : Int) * (15607033823863918381494173696 : Int) = (21885536293106919893514921875 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082F04AtanValue.lo) = N3.frac (21885536293106919893514921875) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((646213690286968099342633740468769 : Int) * 15607033823863918381494173696 + (21885536293106919893514921875 : Int) * 199770032945458155283125423308800) * (199770032945458155283125423308800 : Int) = (926348554838736673979624740468769 : Int) * 199770032945458155283125423308800 * 15607033823863918381494173696 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F04AtanValue.lo)) = N3.frac (926348554838736673979624740468769) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((901668763251 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (351912949363 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.hi) - (1 : Rat)) = N3.frac (351912949363) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2497125411818226941039067791360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (22953605836954920138181 : Int) * (351912949363 : Int) * (2497125411818226941039067791360000 : Int) = (8077671128598578044701399215928703 : Int) * 4542244663422437845000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.hi) - (1 : Rat))) = N3.frac (8077671128598578044701399215928703) (2497125411818226941039067791360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (1507546204135 : Int) * (15607033823863918381494173696 : Int) = (21885536293135954540987890625 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082F04AtanValue.hi) = N3.frac (21885536293135954540987890625) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2497125411818226941039067791360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2497125411818226941039067791360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((8077671128598578044701399215928703 : Int) * 15607033823863918381494173696 + (21885536293135954540987890625 : Int) * 2497125411818226941039067791360000) * (2497125411818226941039067791360000 : Int) = (11579356935500330771259461715928703 : Int) * 2497125411818226941039067791360000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F04AtanValue.hi)) = N3.frac (11579356935500330771259461715928703) (2497125411818226941039067791360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (199770032945458155283125423308800 : Nat) := by decide +kernel
  have hInt79 : (5098517492344 : Int) * 199770032945458155283125423308800 ≤ (926348554838736673979624740468769 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (926348554838736673979624740468769 : Int) * 1099511627776 < ((5098517492344 : Int)+1) * 199770032945458155283125423308800 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F04AtanValue.lo))) = N3.frac (5098517492344) 1099511627776 := root129_rdn_cert (5098517492344 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2497125411818226941039067791360000 : Nat) := by decide +kernel
  have hInt83 : ((5098517492352 : Int)-1) * 2497125411818226941039067791360000 < (11579356935500330771259461715928703 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (11579356935500330771259461715928703 : Int) * 1099511627776 ≤ (5098517492352 : Int) * 2497125411818226941039067791360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F04AtanValue.hi))) = N3.frac (5098517492352) 1099511627776 := root129_rup_cert (5098517492352 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082F04.g.lo = N3.frac (637314686543) (137438953472) := by simp only [q11EdgeS005G017082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5098517492344 : Int) * 137438953472 = (637314686543 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F04AtanValue.lo))) = q11EdgeS005G017082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082F04.g.hi = N3.frac (39832167909) (8589934592) := by simp only [q11EdgeS005G017082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5098517492352 : Int) * 8589934592 = (39832167909 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F04AtanValue.hi))) = q11EdgeS005G017082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082F04.l.lo = N3.frac (1803337526501) (1099511627776) := by simp only [q11EdgeS005G017082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1803337526501 : Int) * 1099511627776 = (1803337526501 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.lo) = q11EdgeS005G017082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082F04.l.hi = N3.frac (901668763251) (549755813888) := by simp only [q11EdgeS005G017082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (901668763251 : Int) * 549755813888 = (901668763251 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F04LogValue.hi) = q11EdgeS005G017082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082F04.a.lo = N3.frac (1507546204133) (1099511627776) := by simp only [q11EdgeS005G017082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1507546204133 : Int) * 1099511627776 = (1507546204133 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082F04AtanValue.lo = q11EdgeS005G017082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082F04.a.hi = N3.frac (1507546204135) (1099511627776) := by simp only [q11EdgeS005G017082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1507546204135 : Int) * 1099511627776 = (1507546204135 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082F04AtanValue.hi = q11EdgeS005G017082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082F04_exact : edge (q11EdgeS005G017082X + frequencyEdge 4) q11EdgeS005G017082Y = q11EdgeS005G017082F04 := by
  rw [q11EdgeS005G017082F04U_exact]
  exact q11EdgeS005G017082F04AtU_exact

end Li2Lean.P0.Q11Data
end
