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

def q11EdgeS005G017082E0U : Rat := ((2513504851553949835681 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082E0LogArgument : Rat := ((27898781938102251278402178197513006900733761 : Rat) / 20631986582389615662979396202888244025000000)
def q11EdgeS005G017082E0AtanArgument : Rat := ((2513504851553949835681 : Rat) / 4645543595675000000000)
theorem q11EdgeS005G017082E0U_exact : q11EdgeS005G017082X = q11EdgeS005G017082E0U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E0U = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2513504851553949835681 : Int) * 4542244663422437845000 = (2513504851553949835681 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082X = q11EdgeS005G017082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G017082E0LogArgument_exact : q11EdgeS005G017082E0U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082E0LogArgument := by
  have hBridge1 : q11EdgeS005G017082E0U = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2513504851553949835681 : Int) * (2513504851553949835681 : Int) * (20631986582389615662979396202888244025000000 : Int) = (6317706638785243399696553197513006900733761 : Int) * 4542244663422437845000 * 4542244663422437845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E0U * q11EdgeS005G017082E0U) = N3.frac (6317706638785243399696553197513006900733761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0U ^ 2) = (q11EdgeS005G017082E0U * q11EdgeS005G017082E0U) := pow_two q11EdgeS005G017082E0U
  have hBridge8 : (q11EdgeS005G017082E0U ^ 2) = N3.frac (6317706638785243399696553197513006900733761) (20631986582389615662979396202888244025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6317706638785243399696553197513006900733761 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 20631986582389615662979396202888244025000000) * (20631986582389615662979396202888244025000000 : Int) = (27898781938102251278402178197513006900733761 : Int) * 20631986582389615662979396202888244025000000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082E0U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (27898781938102251278402178197513006900733761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082E0LogArgument = N3.frac (27898781938102251278402178197513006900733761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27898781938102251278402178197513006900733761 : Int) * 20631986582389615662979396202888244025000000 = (27898781938102251278402178197513006900733761 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082E0U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082E0AtanArgument_exact : q11EdgeS005G017082E0U / q11EdgeS005G017082Y = q11EdgeS005G017082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G017082E0U = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2513504851553949835681 : Int) * 908448932684487569 * (4645543595675000000000 : Int) = (2513504851553949835681 : Int) * 4542244663422437845000 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E0U / q11EdgeS005G017082Y) = N3.frac (2513504851553949835681) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082E0AtanArgument = N3.frac (2513504851553949835681) (4645543595675000000000) := by simp only [q11EdgeS005G017082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2513504851553949835681 : Int) * 4645543595675000000000 = (2513504851553949835681 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082E0U / q11EdgeS005G017082Y) = q11EdgeS005G017082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082E0LogK : Int := 1
def q11EdgeS005G017082E0LogDown : Rat := ((185846349667 : Rat) / 274877906944)
def q11EdgeS005G017082E0LogUp : Rat := ((743385398669 : Rat) / 1099511627776)
def q11EdgeS005G017082E0LogY : Rat := ((-89031557277 : Rat) / 460724256611)
theorem q11EdgeS005G017082E0LogK_exact : logRed q11EdgeS005G017082E0LogArgument = q11EdgeS005G017082E0LogK := by
  have hBridge1 : q11EdgeS005G017082E0LogArgument = N3.frac (27898781938102251278402178197513006900733761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20631986582389615662979396202888244025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (9645389476092711151868916600788897183787841 : Int) * 27898781938102251278402178197513006900733761 + (-13042593674971752524775081399816170408135050 : Int) * 20631986582389615662979396202888244025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082E0LogArgument.num = (27898781938102251278402178197513006900733761 : Int) ∧ q11EdgeS005G017082E0LogArgument.den = (20631986582389615662979396202888244025000000 : Nat) := N3.canonical hInt2 (9645389476092711151868916600788897183787841) (-13042593674971752524775081399816170408135050) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 27898781938102251278402178197513006900733761 := by decide +kernel
  have hInt6 : (27898781938102251278402178197513006900733761 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 27898781938102251278402178197513006900733761 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 20631986582389615662979396202888244025000000 := by decide +kernel
  have hInt9 : (20631986582389615662979396202888244025000000 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 20631986582389615662979396202888244025000000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (41263973164779231325958792405776488050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27898781938102251278402178197513006900733761 : Int) * 1 * (41263973164779231325958792405776488050000000 : Int) = (27898781938102251278402178197513006900733761 : Int) * 20631986582389615662979396202888244025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082E0LogArgument / pow2z (1 : Int)) = N3.frac (27898781938102251278402178197513006900733761) (41263973164779231325958792405776488050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (41263973164779231325958792405776488050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (27898781938102251278402178197513006900733761 : Int) * 3 ≤ (4 : Int) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082E0LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (41263973164779231325958792405776488050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 41263973164779231325958792405776488050000000 ≤ (27898781938102251278402178197513006900733761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G017082E0LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082E0LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 27898781938102251278402178197513006900733761 : Int) - (Nat.log2 20631986582389615662979396202888244025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G017082E0LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G017082E0LogDown_exact : rdn (q11EdgeS005G017082E0LogArgument / pow2z q11EdgeS005G017082E0LogK) = q11EdgeS005G017082E0LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G017082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G017082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E0LogArgument = N3.frac (27898781938102251278402178197513006900733761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41263973164779231325958792405776488050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27898781938102251278402178197513006900733761 : Int) * 1 * (41263973164779231325958792405776488050000000 : Int) = (27898781938102251278402178197513006900733761 : Int) * 20631986582389615662979396202888244025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E0LogArgument / pow2z q11EdgeS005G017082E0LogK) = N3.frac (27898781938102251278402178197513006900733761) (41263973164779231325958792405776488050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (41263973164779231325958792405776488050000000 : Nat) := by decide +kernel
  have hInt17 : (743385398668 : Int) * 41263973164779231325958792405776488050000000 ≤ (27898781938102251278402178197513006900733761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (27898781938102251278402178197513006900733761 : Int) * 1099511627776 < ((743385398668 : Int)+1) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082E0LogArgument / pow2z q11EdgeS005G017082E0LogK)) = N3.frac (743385398668) 1099511627776 := root129_rdn_cert (743385398668 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082E0LogDown = N3.frac (185846349667) (274877906944) := by simp only [q11EdgeS005G017082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (743385398668 : Int) * 274877906944 = (185846349667 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082E0LogArgument / pow2z q11EdgeS005G017082E0LogK)) = q11EdgeS005G017082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082E0LogUp_exact : rup (q11EdgeS005G017082E0LogArgument / pow2z q11EdgeS005G017082E0LogK) = q11EdgeS005G017082E0LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G017082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G017082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E0LogArgument = N3.frac (27898781938102251278402178197513006900733761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41263973164779231325958792405776488050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27898781938102251278402178197513006900733761 : Int) * 1 * (41263973164779231325958792405776488050000000 : Int) = (27898781938102251278402178197513006900733761 : Int) * 20631986582389615662979396202888244025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E0LogArgument / pow2z q11EdgeS005G017082E0LogK) = N3.frac (27898781938102251278402178197513006900733761) (41263973164779231325958792405776488050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (41263973164779231325958792405776488050000000 : Nat) := by decide +kernel
  have hInt17 : ((743385398669 : Int)-1) * 41263973164779231325958792405776488050000000 < (27898781938102251278402178197513006900733761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (27898781938102251278402178197513006900733761 : Int) * 1099511627776 ≤ (743385398669 : Int) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082E0LogArgument / pow2z q11EdgeS005G017082E0LogK)) = N3.frac (743385398669) 1099511627776 := root129_rup_cert (743385398669 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082E0LogUp = N3.frac (743385398669) (1099511627776) := by simp only [q11EdgeS005G017082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (743385398669 : Int) * 1099511627776 = (743385398669 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082E0LogArgument / pow2z q11EdgeS005G017082E0LogK)) = q11EdgeS005G017082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082E0LogY_exact : logCoordinate q11EdgeS005G017082E0LogDown = q11EdgeS005G017082E0LogY := by
  have hBridge1 : q11EdgeS005G017082E0LogDown = N3.frac (185846349667) (274877906944) := by simp only [q11EdgeS005G017082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((185846349667 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-89031557277 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082E0LogDown - (1 : Rat)) = N3.frac (-89031557277) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((185846349667 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (460724256611 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082E0LogDown + (1 : Rat)) = N3.frac (460724256611) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-89031557277 : Int) * 274877906944 * (460724256611 : Int) = (-89031557277 : Int) * 274877906944 * (460724256611 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082E0LogDown - (1 : Rat)) / (q11EdgeS005G017082E0LogDown + (1 : Rat))) = N3.frac (-89031557277) (460724256611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082E0LogDown = ((q11EdgeS005G017082E0LogDown - (1 : Rat)) / (q11EdgeS005G017082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082E0LogDown = N3.frac (-89031557277) (460724256611) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-89031557277 : Int) * 460724256611 = (-89031557277 : Int) * 460724256611 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082E0LogDown = q11EdgeS005G017082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082E0LogH0 : Rat := ((168022310997045017931186680146499639784576033793679791359426095421259659703419358502230034121537254670709824359257946092 : Rat) / 165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385)
def q11EdgeS005G017082E0LogH1 : Rat := ((799602169086296039718020008690314345743732384857280466227997830453924897064684736897671576675649 : Rat) / 2344825929548318531405474574747242881570306292386002480230742142600897412591708828461592625171555)
def q11EdgeS005G017082E0LogH2 : Rat := ((756670981645638800210194670261446205906637247643957187180481149251231072 : Rat) / 3682198504787072500064342190289080958383371538171866544389439082977096985)
def q11EdgeS005G017082E0LogH3 : Rat := ((510464367030244790871253898441143533566212976615 : Rat) / 3469405295582328155063387706171169297631484904157)
def q11EdgeS005G017082E0LogH4 : Rat := ((2406274810647853934151092 : Rat) / 21014417222346099143326779)
def q11EdgeS005G017082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082E0LogP1 : Rat := ((7926618191167731654729 : Rat) / 212266840629758577205321)
def q11EdgeS005G017082E0LogP2 : Rat := ((62831275948551202052190979058476128468063441 : Rat) / 45057211630939326689134905274950250618590713041)
def q11EdgeS005G017082E0LogP3 : Rat := ((498039534908065532165398458201412946191609421453749095789079662489 : Rat) / 9564151960485902597569719974776833658138627371874978037375166449291161)
def q11EdgeS005G017082E0LogP4 : Rat := ((3947769237322988755192934430141145259097063746292834934787624040410937595156280800760481 : Rat) / 2030152319955254139744999631815794702658273846221647169030945578009434989256890760572807467681)
def q11EdgeS005G017082E0LogP5 : Rat := ((31292459451096764676065186978767391491948964673386898149638772483398644043620036211197994202578799639719964649 : Rat) / 430934018954076574165691932851405049846433256666378422982505472201117829919261198402891445345041001633329452008730601)
def q11EdgeS005G017082E0LogP6 : Rat := ((248043378331442225786817128800728665630320732187416516379876483501285436943149183770951987077916791622192808835225108663754153675121 : Rat) / 91473002723266334162067158401151009628099302650368294573893573959803352477899058156682485120796780910388051101774292051135651277999352727921)
theorem q11EdgeS005G017082E0LogH6_exact : hsum (q11EdgeS005G017082E0LogY ^ 2) 6 0 = q11EdgeS005G017082E0LogH6 := by
  have hBridge1 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge8 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082E0LogH5_exact : hsum (q11EdgeS005G017082E0LogY ^ 2) 5 1 = q11EdgeS005G017082E0LogH5 := by
  have hBridge1 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge8 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7926618191167731654729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 212266840629758577205321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH6)) = q11EdgeS005G017082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082E0LogY ^ 2) 5 0 q11EdgeS005G017082E0LogH6 q11EdgeS005G017082E0LogH5 q11EdgeS005G017082E0LogH6_exact hBridge32
theorem q11EdgeS005G017082E0LogH4_exact : hsum (q11EdgeS005G017082E0LogY ^ 2) 4 2 = q11EdgeS005G017082E0LogH4 := by
  have hBridge1 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge8 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E0LogH4 = N3.frac (2406274810647853934151092) (21014417222346099143326779) := by simp only [q11EdgeS005G017082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2334935246927344349258531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7926618191167731654729 : Int) * (1 : Int) * (2334935246927344349258531 : Int) = (7926618191167731654729 : Int) * 212266840629758577205321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH5) = N3.frac (7926618191167731654729) (2334935246927344349258531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2334935246927344349258531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21014417222346099143326779 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2334935246927344349258531 + (7926618191167731654729 : Int) * 9) * (21014417222346099143326779 : Int) = (2406274810647853934151092 : Int) * 9 * 2334935246927344349258531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH5)) = N3.frac (2406274810647853934151092) (21014417222346099143326779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21014417222346099143326779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21014417222346099143326779 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2406274810647853934151092 : Int) * 21014417222346099143326779 = (2406274810647853934151092 : Int) * 21014417222346099143326779 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH5)) = q11EdgeS005G017082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082E0LogY ^ 2) 4 1 q11EdgeS005G017082E0LogH5 q11EdgeS005G017082E0LogH4 q11EdgeS005G017082E0LogH5_exact hBridge32
theorem q11EdgeS005G017082E0LogH3_exact : hsum (q11EdgeS005G017082E0LogY ^ 2) 3 3 = q11EdgeS005G017082E0LogH3 := by
  have hBridge1 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge8 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E0LogH3 = N3.frac (510464367030244790871253898441143533566212976615) (3469405295582328155063387706171169297631484904157) := by simp only [q11EdgeS005G017082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082E0LogH4 = N3.frac (2406274810647853934151092) (21014417222346099143326779) := by simp only [q11EdgeS005G017082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21014417222346099143326779 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (495629327940332593580483958024452756804497843451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7926618191167731654729 : Int) * (2406274810647853934151092 : Int) * (495629327940332593580483958024452756804497843451 : Int) = (2119291298558885327252848630955825251673590452 : Int) * 212266840629758577205321 * 21014417222346099143326779 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH4) = N3.frac (2119291298558885327252848630955825251673590452) (495629327940332593580483958024452756804497843451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (495629327940332593580483958024452756804497843451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3469405295582328155063387706171169297631484904157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 495629327940332593580483958024452756804497843451 + (2119291298558885327252848630955825251673590452 : Int) * 7) * (3469405295582328155063387706171169297631484904157 : Int) = (510464367030244790871253898441143533566212976615 : Int) * 7 * 495629327940332593580483958024452756804497843451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH4)) = N3.frac (510464367030244790871253898441143533566212976615) (3469405295582328155063387706171169297631484904157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3469405295582328155063387706171169297631484904157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3469405295582328155063387706171169297631484904157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (510464367030244790871253898441143533566212976615 : Int) * 3469405295582328155063387706171169297631484904157 = (510464367030244790871253898441143533566212976615 : Int) * 3469405295582328155063387706171169297631484904157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH4)) = q11EdgeS005G017082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082E0LogY ^ 2) 3 2 q11EdgeS005G017082E0LogH4 q11EdgeS005G017082E0LogH3 q11EdgeS005G017082E0LogH4_exact hBridge32
theorem q11EdgeS005G017082E0LogH2_exact : hsum (q11EdgeS005G017082E0LogY ^ 2) 2 4 = q11EdgeS005G017082E0LogH2 := by
  have hBridge1 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge8 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E0LogH2 = N3.frac (756670981645638800210194670261446205906637247643957187180481149251231072) (3682198504787072500064342190289080958383371538171866544389439082977096985) := by simp only [q11EdgeS005G017082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082E0LogH3 = N3.frac (510464367030244790871253898441143533566212976615) (3469405295582328155063387706171169297631484904157) := by simp only [q11EdgeS005G017082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3469405295582328155063387706171169297631484904157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (736439700957414500012868438057816191676674307634373308877887816595419397 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7926618191167731654729 : Int) * (510464367030244790871253898441143533566212976615 : Int) * (736439700957414500012868438057816191676674307634373308877887816595419397 : Int) = (4046256137644860039465246440726002845992588001916775660518666531162335 : Int) * 212266840629758577205321 * 3469405295582328155063387706171169297631484904157 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH3) = N3.frac (4046256137644860039465246440726002845992588001916775660518666531162335) (736439700957414500012868438057816191676674307634373308877887816595419397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (736439700957414500012868438057816191676674307634373308877887816595419397 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3682198504787072500064342190289080958383371538171866544389439082977096985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 736439700957414500012868438057816191676674307634373308877887816595419397 + (4046256137644860039465246440726002845992588001916775660518666531162335 : Int) * 5) * (3682198504787072500064342190289080958383371538171866544389439082977096985 : Int) = (756670981645638800210194670261446205906637247643957187180481149251231072 : Int) * 5 * 736439700957414500012868438057816191676674307634373308877887816595419397 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH3)) = N3.frac (756670981645638800210194670261446205906637247643957187180481149251231072) (3682198504787072500064342190289080958383371538171866544389439082977096985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3682198504787072500064342190289080958383371538171866544389439082977096985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3682198504787072500064342190289080958383371538171866544389439082977096985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (756670981645638800210194670261446205906637247643957187180481149251231072 : Int) * 3682198504787072500064342190289080958383371538171866544389439082977096985 = (756670981645638800210194670261446205906637247643957187180481149251231072 : Int) * 3682198504787072500064342190289080958383371538171866544389439082977096985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH3)) = q11EdgeS005G017082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082E0LogY ^ 2) 2 3 q11EdgeS005G017082E0LogH3 q11EdgeS005G017082E0LogH2 q11EdgeS005G017082E0LogH3_exact hBridge32
theorem q11EdgeS005G017082E0LogH1_exact : hsum (q11EdgeS005G017082E0LogY ^ 2) 1 5 = q11EdgeS005G017082E0LogH1 := by
  have hBridge1 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge8 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E0LogH1 = N3.frac (799602169086296039718020008690314345743732384857280466227997830453924897064684736897671576675649) (2344825929548318531405474574747242881570306292386002480230742142600897412591708828461592625171555) := by simp only [q11EdgeS005G017082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082E0LogH2 = N3.frac (756670981645638800210194670261446205906637247643957187180481149251231072) (3682198504787072500064342190289080958383371538171866544389439082977096985) := by simp only [q11EdgeS005G017082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3682198504787072500064342190289080958383371538171866544389439082977096985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (781608643182772843801824858249080960523435430795334160076914047533632470863902942820530875057185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7926618191167731654729 : Int) * (756670981645638800210194670261446205906637247643957187180481149251231072 : Int) * (781608643182772843801824858249080960523435430795334160076914047533632470863902942820530875057185 : Int) = (5997841967841065305398383480411128406765651353982102050361260973430808733593931359046900539488 : Int) * 212266840629758577205321 * 3682198504787072500064342190289080958383371538171866544389439082977096985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH2) = N3.frac (5997841967841065305398383480411128406765651353982102050361260973430808733593931359046900539488) (781608643182772843801824858249080960523435430795334160076914047533632470863902942820530875057185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (781608643182772843801824858249080960523435430795334160076914047533632470863902942820530875057185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2344825929548318531405474574747242881570306292386002480230742142600897412591708828461592625171555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 781608643182772843801824858249080960523435430795334160076914047533632470863902942820530875057185 + (5997841967841065305398383480411128406765651353982102050361260973430808733593931359046900539488 : Int) * 3) * (2344825929548318531405474574747242881570306292386002480230742142600897412591708828461592625171555 : Int) = (799602169086296039718020008690314345743732384857280466227997830453924897064684736897671576675649 : Int) * 3 * 781608643182772843801824858249080960523435430795334160076914047533632470863902942820530875057185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH2)) = N3.frac (799602169086296039718020008690314345743732384857280466227997830453924897064684736897671576675649) (2344825929548318531405474574747242881570306292386002480230742142600897412591708828461592625171555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2344825929548318531405474574747242881570306292386002480230742142600897412591708828461592625171555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2344825929548318531405474574747242881570306292386002480230742142600897412591708828461592625171555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (799602169086296039718020008690314345743732384857280466227997830453924897064684736897671576675649 : Int) * 2344825929548318531405474574747242881570306292386002480230742142600897412591708828461592625171555 = (799602169086296039718020008690314345743732384857280466227997830453924897064684736897671576675649 : Int) * 2344825929548318531405474574747242881570306292386002480230742142600897412591708828461592625171555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH2)) = q11EdgeS005G017082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082E0LogY ^ 2) 1 4 q11EdgeS005G017082E0LogH2 q11EdgeS005G017082E0LogH1 q11EdgeS005G017082E0LogH2_exact hBridge32
theorem q11EdgeS005G017082E0LogH0_exact : hsum (q11EdgeS005G017082E0LogY ^ 2) 0 6 = q11EdgeS005G017082E0LogH0 := by
  have hBridge1 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge8 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082E0LogH0 = N3.frac (168022310997045017931186680146499639784576033793679791359426095421259659703419358502230034121537254670709824359257946092) (165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385) := by simp only [q11EdgeS005G017082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082E0LogH1 = N3.frac (799602169086296039718020008690314345743732384857280466227997830453924897064684736897671576675649) (2344825929548318531405474574747242881570306292386002480230742142600897412591708828461592625171555) := by simp only [q11EdgeS005G017082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2344825929548318531405474574747242881570306292386002480230742142600897412591708828461592625171555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7926618191167731654729 : Int) * (799602169086296039718020008690314345743732384857280466227997830453924897064684736897671576675649 : Int) * (165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 : Int) = (2112713699725536877395285998708695593699229977124098511161488623829295184503797117116827663696469041877985335896664707 : Int) * 212266840629758577205321 * 2344825929548318531405474574747242881570306292386002480230742142600897412591708828461592625171555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH1) = N3.frac (2112713699725536877395285998708695593699229977124098511161488623829295184503797117116827663696469041877985335896664707) (165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 + (2112713699725536877395285998708695593699229977124098511161488623829295184503797117116827663696469041877985335896664707 : Int) * 1) * (165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 : Int) = (168022310997045017931186680146499639784576033793679791359426095421259659703419358502230034121537254670709824359257946092 : Int) * 1 * 165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH1)) = N3.frac (168022310997045017931186680146499639784576033793679791359426095421259659703419358502230034121537254670709824359257946092) (165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (168022310997045017931186680146499639784576033793679791359426095421259659703419358502230034121537254670709824359257946092 : Int) * 165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 = (168022310997045017931186680146499639784576033793679791359426095421259659703419358502230034121537254670709824359257946092 : Int) * 165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082E0LogY ^ 2) * q11EdgeS005G017082E0LogH1)) = q11EdgeS005G017082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082E0LogY ^ 2) 0 5 q11EdgeS005G017082E0LogH1 q11EdgeS005G017082E0LogH0 q11EdgeS005G017082E0LogH1_exact hBridge32
theorem q11EdgeS005G017082E0LogP0_exact : (q11EdgeS005G017082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082E0LogP0 := by
  have hBridge1 : q11EdgeS005G017082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082E0LogP1_exact : (q11EdgeS005G017082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082E0LogP1 := by
  have hBridge1 : q11EdgeS005G017082E0LogP1 = N3.frac (7926618191167731654729) (212266840629758577205321) := by simp only [q11EdgeS005G017082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge10 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7926618191167731654729 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 1 * 212266840629758577205321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E0LogP0 * (q11EdgeS005G017082E0LogY ^ 2)) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7926618191167731654729 : Int) * 212266840629758577205321 = (7926618191167731654729 : Int) * 212266840629758577205321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082E0LogP0 * (q11EdgeS005G017082E0LogY ^ 2)) = q11EdgeS005G017082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E0LogY ^ 2) 0 q11EdgeS005G017082E0LogP0 q11EdgeS005G017082E0LogP1 q11EdgeS005G017082E0LogP0_exact hBridge19
theorem q11EdgeS005G017082E0LogP2_exact : (q11EdgeS005G017082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082E0LogP2 := by
  have hBridge1 : q11EdgeS005G017082E0LogP2 = N3.frac (62831275948551202052190979058476128468063441) (45057211630939326689134905274950250618590713041) := by simp only [q11EdgeS005G017082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E0LogP1 = N3.frac (7926618191167731654729) (212266840629758577205321) := by simp only [q11EdgeS005G017082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge10 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge9.trans hBridge8
  have hInt11 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (45057211630939326689134905274950250618590713041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7926618191167731654729 : Int) * (7926618191167731654729 : Int) * (45057211630939326689134905274950250618590713041 : Int) = (62831275948551202052190979058476128468063441 : Int) * 212266840629758577205321 * 212266840629758577205321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E0LogP1 * (q11EdgeS005G017082E0LogY ^ 2)) = N3.frac (62831275948551202052190979058476128468063441) (45057211630939326689134905274950250618590713041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45057211630939326689134905274950250618590713041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (45057211630939326689134905274950250618590713041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (62831275948551202052190979058476128468063441 : Int) * 45057211630939326689134905274950250618590713041 = (62831275948551202052190979058476128468063441 : Int) * 45057211630939326689134905274950250618590713041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082E0LogP1 * (q11EdgeS005G017082E0LogY ^ 2)) = q11EdgeS005G017082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E0LogY ^ 2) 1 q11EdgeS005G017082E0LogP1 q11EdgeS005G017082E0LogP2 q11EdgeS005G017082E0LogP1_exact hBridge19
theorem q11EdgeS005G017082E0LogP3_exact : (q11EdgeS005G017082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082E0LogP3 := by
  have hBridge1 : q11EdgeS005G017082E0LogP3 = N3.frac (498039534908065532165398458201412946191609421453749095789079662489) (9564151960485902597569719974776833658138627371874978037375166449291161) := by simp only [q11EdgeS005G017082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E0LogP2 = N3.frac (62831275948551202052190979058476128468063441) (45057211630939326689134905274950250618590713041) := by simp only [q11EdgeS005G017082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge10 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge9.trans hBridge8
  have hInt11 : (45057211630939326689134905274950250618590713041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9564151960485902597569719974776833658138627371874978037375166449291161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (62831275948551202052190979058476128468063441 : Int) * (7926618191167731654729 : Int) * (9564151960485902597569719974776833658138627371874978037375166449291161 : Int) = (498039534908065532165398458201412946191609421453749095789079662489 : Int) * 45057211630939326689134905274950250618590713041 * 212266840629758577205321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E0LogP2 * (q11EdgeS005G017082E0LogY ^ 2)) = N3.frac (498039534908065532165398458201412946191609421453749095789079662489) (9564151960485902597569719974776833658138627371874978037375166449291161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9564151960485902597569719974776833658138627371874978037375166449291161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9564151960485902597569719974776833658138627371874978037375166449291161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (498039534908065532165398458201412946191609421453749095789079662489 : Int) * 9564151960485902597569719974776833658138627371874978037375166449291161 = (498039534908065532165398458201412946191609421453749095789079662489 : Int) * 9564151960485902597569719974776833658138627371874978037375166449291161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082E0LogP2 * (q11EdgeS005G017082E0LogY ^ 2)) = q11EdgeS005G017082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E0LogY ^ 2) 2 q11EdgeS005G017082E0LogP2 q11EdgeS005G017082E0LogP3 q11EdgeS005G017082E0LogP2_exact hBridge19
theorem q11EdgeS005G017082E0LogP4_exact : (q11EdgeS005G017082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082E0LogP4 := by
  have hBridge1 : q11EdgeS005G017082E0LogP4 = N3.frac (3947769237322988755192934430141145259097063746292834934787624040410937595156280800760481) (2030152319955254139744999631815794702658273846221647169030945578009434989256890760572807467681) := by simp only [q11EdgeS005G017082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E0LogP3 = N3.frac (498039534908065532165398458201412946191609421453749095789079662489) (9564151960485902597569719974776833658138627371874978037375166449291161) := by simp only [q11EdgeS005G017082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge10 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge9.trans hBridge8
  have hInt11 : (9564151960485902597569719974776833658138627371874978037375166449291161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2030152319955254139744999631815794702658273846221647169030945578009434989256890760572807467681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (498039534908065532165398458201412946191609421453749095789079662489 : Int) * (7926618191167731654729 : Int) * (2030152319955254139744999631815794702658273846221647169030945578009434989256890760572807467681 : Int) = (3947769237322988755192934430141145259097063746292834934787624040410937595156280800760481 : Int) * 9564151960485902597569719974776833658138627371874978037375166449291161 * 212266840629758577205321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E0LogP3 * (q11EdgeS005G017082E0LogY ^ 2)) = N3.frac (3947769237322988755192934430141145259097063746292834934787624040410937595156280800760481) (2030152319955254139744999631815794702658273846221647169030945578009434989256890760572807467681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2030152319955254139744999631815794702658273846221647169030945578009434989256890760572807467681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2030152319955254139744999631815794702658273846221647169030945578009434989256890760572807467681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3947769237322988755192934430141145259097063746292834934787624040410937595156280800760481 : Int) * 2030152319955254139744999631815794702658273846221647169030945578009434989256890760572807467681 = (3947769237322988755192934430141145259097063746292834934787624040410937595156280800760481 : Int) * 2030152319955254139744999631815794702658273846221647169030945578009434989256890760572807467681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082E0LogP3 * (q11EdgeS005G017082E0LogY ^ 2)) = q11EdgeS005G017082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E0LogY ^ 2) 3 q11EdgeS005G017082E0LogP3 q11EdgeS005G017082E0LogP4 q11EdgeS005G017082E0LogP3_exact hBridge19
theorem q11EdgeS005G017082E0LogP5_exact : (q11EdgeS005G017082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082E0LogP5 := by
  have hBridge1 : q11EdgeS005G017082E0LogP5 = N3.frac (31292459451096764676065186978767391491948964673386898149638772483398644043620036211197994202578799639719964649) (430934018954076574165691932851405049846433256666378422982505472201117829919261198402891445345041001633329452008730601) := by simp only [q11EdgeS005G017082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E0LogP4 = N3.frac (3947769237322988755192934430141145259097063746292834934787624040410937595156280800760481) (2030152319955254139744999631815794702658273846221647169030945578009434989256890760572807467681) := by simp only [q11EdgeS005G017082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge10 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge9.trans hBridge8
  have hInt11 : (2030152319955254139744999631815794702658273846221647169030945578009434989256890760572807467681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (430934018954076574165691932851405049846433256666378422982505472201117829919261198402891445345041001633329452008730601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3947769237322988755192934430141145259097063746292834934787624040410937595156280800760481 : Int) * (7926618191167731654729 : Int) * (430934018954076574165691932851405049846433256666378422982505472201117829919261198402891445345041001633329452008730601 : Int) = (31292459451096764676065186978767391491948964673386898149638772483398644043620036211197994202578799639719964649 : Int) * 2030152319955254139744999631815794702658273846221647169030945578009434989256890760572807467681 * 212266840629758577205321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E0LogP4 * (q11EdgeS005G017082E0LogY ^ 2)) = N3.frac (31292459451096764676065186978767391491948964673386898149638772483398644043620036211197994202578799639719964649) (430934018954076574165691932851405049846433256666378422982505472201117829919261198402891445345041001633329452008730601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430934018954076574165691932851405049846433256666378422982505472201117829919261198402891445345041001633329452008730601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (430934018954076574165691932851405049846433256666378422982505472201117829919261198402891445345041001633329452008730601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31292459451096764676065186978767391491948964673386898149638772483398644043620036211197994202578799639719964649 : Int) * 430934018954076574165691932851405049846433256666378422982505472201117829919261198402891445345041001633329452008730601 = (31292459451096764676065186978767391491948964673386898149638772483398644043620036211197994202578799639719964649 : Int) * 430934018954076574165691932851405049846433256666378422982505472201117829919261198402891445345041001633329452008730601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082E0LogP4 * (q11EdgeS005G017082E0LogY ^ 2)) = q11EdgeS005G017082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E0LogY ^ 2) 4 q11EdgeS005G017082E0LogP4 q11EdgeS005G017082E0LogP5 q11EdgeS005G017082E0LogP4_exact hBridge19
theorem q11EdgeS005G017082E0LogP6_exact : (q11EdgeS005G017082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082E0LogP6 := by
  have hBridge1 : q11EdgeS005G017082E0LogP6 = N3.frac (248043378331442225786817128800728665630320732187416516379876483501285436943149183770951987077916791622192808835225108663754153675121) (91473002723266334162067158401151009628099302650368294573893573959803352477899058156682485120796780910388051101774292051135651277999352727921) := by simp only [q11EdgeS005G017082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082E0LogP5 = N3.frac (31292459451096764676065186978767391491948964673386898149638772483398644043620036211197994202578799639719964649) (430934018954076574165691932851405049846433256666378422982505472201117829919261198402891445345041001633329452008730601) := by simp only [q11EdgeS005G017082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge10 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge9.trans hBridge8
  have hInt11 : (430934018954076574165691932851405049846433256666378422982505472201117829919261198402891445345041001633329452008730601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (91473002723266334162067158401151009628099302650368294573893573959803352477899058156682485120796780910388051101774292051135651277999352727921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31292459451096764676065186978767391491948964673386898149638772483398644043620036211197994202578799639719964649 : Int) * (7926618191167731654729 : Int) * (91473002723266334162067158401151009628099302650368294573893573959803352477899058156682485120796780910388051101774292051135651277999352727921 : Int) = (248043378331442225786817128800728665630320732187416516379876483501285436943149183770951987077916791622192808835225108663754153675121 : Int) * 430934018954076574165691932851405049846433256666378422982505472201117829919261198402891445345041001633329452008730601 * 212266840629758577205321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082E0LogP5 * (q11EdgeS005G017082E0LogY ^ 2)) = N3.frac (248043378331442225786817128800728665630320732187416516379876483501285436943149183770951987077916791622192808835225108663754153675121) (91473002723266334162067158401151009628099302650368294573893573959803352477899058156682485120796780910388051101774292051135651277999352727921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (91473002723266334162067158401151009628099302650368294573893573959803352477899058156682485120796780910388051101774292051135651277999352727921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (91473002723266334162067158401151009628099302650368294573893573959803352477899058156682485120796780910388051101774292051135651277999352727921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (248043378331442225786817128800728665630320732187416516379876483501285436943149183770951987077916791622192808835225108663754153675121 : Int) * 91473002723266334162067158401151009628099302650368294573893573959803352477899058156682485120796780910388051101774292051135651277999352727921 = (248043378331442225786817128800728665630320732187416516379876483501285436943149183770951987077916791622192808835225108663754153675121 : Int) * 91473002723266334162067158401151009628099302650368294573893573959803352477899058156682485120796780910388051101774292051135651277999352727921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082E0LogP5 * (q11EdgeS005G017082E0LogY ^ 2)) = q11EdgeS005G017082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E0LogY ^ 2) 5 q11EdgeS005G017082E0LogP5 q11EdgeS005G017082E0LogP6 q11EdgeS005G017082E0LogP5_exact hBridge19
def q11EdgeS005G017082E0LogPositive : QI := ⟨((82941772475 : Rat) / 274877906944), ((331767092297 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G017082E0LogPositive_exact : logPos q11EdgeS005G017082E0LogArgument q11EdgeS005G017082E0LogK = q11EdgeS005G017082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082E0LogArgument q11EdgeS005G017082E0LogK q11EdgeS005G017082E0LogDown q11EdgeS005G017082E0LogUp q11EdgeS005G017082E0LogY q11EdgeS005G017082E0LogH0 q11EdgeS005G017082E0LogP6 q11EdgeS005G017082E0LogPositive
    q11EdgeS005G017082E0LogDown_exact q11EdgeS005G017082E0LogUp_exact q11EdgeS005G017082E0LogY_exact q11EdgeS005G017082E0LogH0_exact q11EdgeS005G017082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082E0LogDown = N3.frac (185846349667) (274877906944) := by simp only [q11EdgeS005G017082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082E0LogUp = N3.frac (743385398669) (1099511627776) := by simp only [q11EdgeS005G017082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082E0LogY = N3.frac (-89031557277) (460724256611) := by simp only [q11EdgeS005G017082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082E0LogH0 = N3.frac (168022310997045017931186680146499639784576033793679791359426095421259659703419358502230034121537254670709824359257946092) (165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385) := by simp only [q11EdgeS005G017082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082E0LogP6 = N3.frac (248043378331442225786817128800728665630320732187416516379876483501285436943149183770951987077916791622192808835225108663754153675121) (91473002723266334162067158401151009628099302650368294573893573959803352477899058156682485120796780910388051101774292051135651277999352727921) := by simp only [q11EdgeS005G017082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (185846349667 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (460724256611 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-89031557277 : Int) * 1 < (0 : Int) * 460724256611 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G017082E0LogY) = N3.frac (89031557277) (460724256611) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-89031557277) (460724256611))
  have hInt18 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-89031557277 : Int) * (168022310997045017931186680146499639784576033793679791359426095421259659703419358502230034121537254670709824359257946092 : Int) * (76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235 : Int) = (-14959288005347320491687938958042561430540349093863489945014154108346346836374509449241890215121308468504637501687883652707276311484 : Int) * 460724256611 * 165909597297319481053791394147790944190876803816555692848264606797430364518915561385113206457840785628831839023361281385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogH0) = N3.frac (-14959288005347320491687938958042561430540349093863489945014154108346346836374509449241890215121308468504637501687883652707276311484) (76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-14959288005347320491687938958042561430540349093863489945014154108346346836374509449241890215121308468504637501687883652707276311484 : Int) * (76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235 : Int) = (-29918576010694640983375877916085122861080698187726979890028308216692693672749018898483780430242616937009275003375767305414552622968 : Int) * 1 * 76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogH0)) = N3.frac (-29918576010694640983375877916085122861080698187726979890028308216692693672749018898483780430242616937009275003375767305414552622968) (76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (91473002723266334162067158401151009628099302650368294573893573959803352477899058156682485120796780910388051101774292051135651277999352727921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42143831179652860360581505149427482237658154790478434562920981870460347166125648376334593919243165420940370651402040208370279333375583884910577668535731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (89031557277 : Int) * (248043378331442225786817128800728665630320732187416516379876483501285436943149183770951987077916791622192808835225108663754153675121 : Int) * (42143831179652860360581505149427482237658154790478434562920981870460347166125648376334593919243165420940370651402040208370279333375583884910577668535731 : Int) = (22083688245096379215155375594346760513401681575624551076730781831030039882329958347659310686344512695151332804150855917185576866773195361405517 : Int) * 460724256611 * 91473002723266334162067158401151009628099302650368294573893573959803352477899058156682485120796780910388051101774292051135651277999352727921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G017082E0LogY) * q11EdgeS005G017082E0LogP6) = N3.frac (22083688245096379215155375594346760513401681575624551076730781831030039882329958347659310686344512695151332804150855917185576866773195361405517) (42143831179652860360581505149427482237658154790478434562920981870460347166125648376334593919243165420940370651402040208370279333375583884910577668535731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (460724256611 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-89031557277 : Int) * (-89031557277 : Int) * (212266840629758577205321 : Int) = (7926618191167731654729 : Int) * 460724256611 * 460724256611 := by decide +kernel
  have hBridge37 : (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) = N3.frac (7926618191167731654729) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G017082E0LogY ^ 2) = (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogY) := pow_two q11EdgeS005G017082E0LogY
  have hBridge39 : (q11EdgeS005G017082E0LogY ^ 2) = N3.frac (7926618191167731654729) (212266840629758577205321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 212266840629758577205321 - (7926618191167731654729 : Int) * 1) * (212266840629758577205321 : Int) = (204340222438590845550592 : Int) * 1 * 212266840629758577205321 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G017082E0LogY ^ 2)) = N3.frac (204340222438590845550592) (212266840629758577205321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (42143831179652860360581505149427482237658154790478434562920981870460347166125648376334593919243165420940370651402040208370279333375583884910577668535731 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (212266840629758577205321 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (40570066488554399603274274199710987727498954610970884099008278057906410331099836852991843922088196211992968399634043893465507267683397212729067974950912 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (204340222438590845550592 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (22083688245096379215155375594346760513401681575624551076730781831030039882329958347659310686344512695151332804150855917185576866773195361405517 : Int) * 212266840629758577205321 * (40570066488554399603274274199710987727498954610970884099008278057906410331099836852991843922088196211992968399634043893465507267683397212729067974950912 : Int) = (22083688245096379215155375594346760513401681575624551076730781831030039882329958347659310686344512695151332804150855917185576866773195361405517 : Int) * 42143831179652860360581505149427482237658154790478434562920981870460347166125648376334593919243165420940370651402040208370279333375583884910577668535731 * (204340222438590845550592 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G017082E0LogY) * q11EdgeS005G017082E0LogP6) / ((1 : Rat) - (q11EdgeS005G017082E0LogY ^ 2))) = N3.frac (22083688245096379215155375594346760513401681575624551076730781831030039882329958347659310686344512695151332804150855917185576866773195361405517) (40570066488554399603274274199710987727498954610970884099008278057906410331099836852991843922088196211992968399634043893465507267683397212729067974950912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (40570066488554399603274274199710987727498954610970884099008278057906410331099836852991843922088196211992968399634043893465507267683397212729067974950912 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (20285033244277199801637137099855493863749477305485442049504139028953205165549918426495921961044098105996484199817021946732753633841698606364533987475456 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (22083688245096379215155375594346760513401681575624551076730781831030039882329958347659310686344512695151332804150855917185576866773195361405517 : Int) * (20285033244277199801637137099855493863749477305485442049504139028953205165549918426495921961044098105996484199817021946732753633841698606364533987475456 : Int) = (22083688245096379215155375594346760513401681575624551076730781831030039882329958347659310686344512695151332804150855917185576866773195361405517 : Int) * 1 * 40570066488554399603274274199710987727498954610970884099008278057906410331099836852991843922088196211992968399634043893465507267683397212729067974950912 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G017082E0LogY) * q11EdgeS005G017082E0LogP6) / ((1 : Rat) - (q11EdgeS005G017082E0LogY ^ 2)))) = N3.frac (22083688245096379215155375594346760513401681575624551076730781831030039882329958347659310686344512695151332804150855917185576866773195361405517) (20285033244277199801637137099855493863749477305485442049504139028953205165549918426495921961044098105996484199817021946732753633841698606364533987475456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G017082E0LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G017082E0LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G017082E0LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G017082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((743385398669 : Int) * 274877906944 - (185846349667 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G017082E0LogUp - q11EdgeS005G017082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (743385398668 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (185846349667 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (743385398668 : Int) = (1 : Int) * 1099511627776 * (185846349667 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082E0LogUp - q11EdgeS005G017082E0LogDown) / q11EdgeS005G017082E0LogDown) = N3.frac (1) (743385398668) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (20285033244277199801637137099855493863749477305485442049504139028953205165549918426495921961044098105996484199817021946732753633841698606364533987475456 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (64543287595427453914299981681358389566475609608362770157513169637578380072204285902487024421503948519079722453963251648695125198587222838432608141967360 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-29918576010694640983375877916085122861080698187726979890028308216692693672749018898483780430242616937009275003375767305414552622968 : Int) * 20285033244277199801637137099855493863749477305485442049504139028953205165549918426495921961044098105996484199817021946732753633841698606364533987475456 - (22083688245096379215155375594346760513401681575624551076730781831030039882329958347659310686344512695151332804150855917185576866773195361405517 : Int) * 76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235) * (64543287595427453914299981681358389566475609608362770157513169637578380072204285902487024421503948519079722453963251648695125198587222838432608141967360 : Int) = (-25262679727585416577180815815033932231938079025032084946372367488465319120044704472292761778867352802906052056106338598986268259936652019581286421601013 : Int) * 76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235 * 20285033244277199801637137099855493863749477305485442049504139028953205165549918426495921961044098105996484199817021946732753633841698606364533987475456 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082E0LogY) * q11EdgeS005G017082E0LogP6) / ((1 : Rat) - (q11EdgeS005G017082E0LogY ^ 2))))) = N3.frac (-25262679727585416577180815815033932231938079025032084946372367488465319120044704472292761778867352802906052056106338598986268259936652019581286421601013) (64543287595427453914299981681358389566475609608362770157513169637578380072204285902487024421503948519079722453963251648695125198587222838432608141967360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G017082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (64543287595427453914299981681358389566475609608362770157513169637578380072204285902487024421503948519079722453963251648695125198587222838432608141967360 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (6155327567618127242498396080146635967872200928531910911322895969159925467701366987465574686193842746646854634662938275212776679857942851870785536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-25262679727585416577180815815033932231938079025032084946372367488465319120044704472292761778867352802906052056106338598986268259936652019581286421601013 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 64543287595427453914299981681358389566475609608362770157513169637578380072204285902487024421503948519079722453963251648695125198587222838432608141967360) * (6155327567618127242498396080146635967872200928531910911322895969159925467701366987465574686193842746646854634662938275212776679857942851870785536000000000000000000000 : Int) = (1857311066937905801916906524455118666546971097989509898913806093722889199823201033120148645056807370327558292393141100169376748427109598019823798711545753612616239387 : Int) * 64543287595427453914299981681358389566475609608362770157513169637578380072204285902487024421503948519079722453963251648695125198587222838432608141967360 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082E0LogY) * q11EdgeS005G017082E0LogP6) / ((1 : Rat) - (q11EdgeS005G017082E0LogY ^ 2))))) + ((q11EdgeS005G017082E0LogK : Rat) * L2.lo)) = N3.frac (1857311066937905801916906524455118666546971097989509898913806093722889199823201033120148645056807370327558292393141100169376748427109598019823798711545753612616239387) (6155327567618127242498396080146635967872200928531910911322895969159925467701366987465574686193842746646854634662938275212776679857942851870785536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (20285033244277199801637137099855493863749477305485442049504139028953205165549918426495921961044098105996484199817021946732753633841698606364533987475456 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (709976163549701993057299798494942285231231705691990471732644866013362180794247144927357268636543433709876946993595768135646377184459451222758689561640960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-29918576010694640983375877916085122861080698187726979890028308216692693672749018898483780430242616937009275003375767305414552622968 : Int) * 20285033244277199801637137099855493863749477305485442049504139028953205165549918426495921961044098105996484199817021946732753633841698606364533987475456 + (22083688245096379215155375594346760513401681575624551076730781831030039882329958347659310686344512695151332804150855917185576866773195361405517 : Int) * 76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235) * (709976163549701993057299798494942285231231705691990471732644866013362180794247144927357268636543433709876946993595768135646377184459451222758689561640960 : Int) = (-277889475457581405192242428904496962947045633337235224116377467001963782148388957432123295231389132787850683956576428298289036656312791541270475339224953 : Int) * 76438575879437892651476338971810278630179504326666309201996760188168322158016122667036019527367260471039761202366146628584517486235 * 20285033244277199801637137099855493863749477305485442049504139028953205165549918426495921961044098105996484199817021946732753633841698606364533987475456 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082E0LogY) * q11EdgeS005G017082E0LogP6) / ((1 : Rat) - (q11EdgeS005G017082E0LogY ^ 2))))) = N3.frac (-277889475457581405192242428904496962947045633337235224116377467001963782148388957432123295231389132787850683956576428298289036656312791541270475339224953) (709976163549701993057299798494942285231231705691990471732644866013362180794247144927357268636543433709876946993595768135646377184459451222758689561640960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (709976163549701993057299798494942285231231705691990471732644866013362180794247144927357268636543433709876946993595768135646377184459451222758689561640960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (743385398668 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (709976163549701993057299798494942285231231705691990471732644866013362180794247144927357268636543433709876946993595768135646377184459451222758689561640960 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-277889475457581405192242428904496962947045633337235224116377467001963782148388957432123295231389132787850683956576428298289036656312791541270475339224953 : Int) * 743385398668 + (1 : Int) * 709976163549701993057299798494942285231231705691990471732644866013362180794247144927357268636543433709876946993595768135646377184459451222758689561640960) * (709976163549701993057299798494942285231231705691990471732644866013362180794247144927357268636543433709876946993595768135646377184459451222758689561640960 : Int) = (-277889475456626347203718791994529691377586039409574806226362856678392582314480193069034214820929077511853419198164124794347764692422431799087727833274233 : Int) * 709976163549701993057299798494942285231231705691990471732644866013362180794247144927357268636543433709876946993595768135646377184459451222758689561640960 * 743385398668 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082E0LogY) * q11EdgeS005G017082E0LogP6) / ((1 : Rat) - (q11EdgeS005G017082E0LogY ^ 2))))) + ((q11EdgeS005G017082E0LogUp - q11EdgeS005G017082E0LogDown) / q11EdgeS005G017082E0LogDown)) = N3.frac (-277889475456626347203718791994529691377586039409574806226362856678392582314480193069034214820929077511853419198164124794347764692422431799087727833274233) (709976163549701993057299798494942285231231705691990471732644866013362180794247144927357268636543433709876946993595768135646377184459451222758689561640960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G017082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (709976163549701993057299798494942285231231705691990471732644866013362180794247144927357268636543433709876946993595768135646377184459451222758689561640960 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (67708603243799399667482356881612995646594210213851020024551855660759180144715036862121321548132270213115400981292321027340543478437371370578640896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-277889475456626347203718791994529691377586039409574806226362856678392582314480193069034214820929077511853419198164124794347764692422431799087727833274233 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 709976163549701993057299798494942285231231705691990471732644866013362180794247144927357268636543433709876946993595768135646377184459451222758689561640960) * (67708603243799399667482356881612995646594210213851020024551855660759180144715036862121321548132270213115400981292321027340543478437371370578640896000000000000000000000 : Int) = (20430421883832569284684238192650682579520928757598150917333904518021666306787835512900233778734741538179911110699603908142428053219973784284390710151169535315900242903 : Int) * 709976163549701993057299798494942285231231705691990471732644866013362180794247144927357268636543433709876946993595768135646377184459451222758689561640960 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082E0LogY) * q11EdgeS005G017082E0LogP6) / ((1 : Rat) - (q11EdgeS005G017082E0LogY ^ 2))))) + ((q11EdgeS005G017082E0LogUp - q11EdgeS005G017082E0LogDown) / q11EdgeS005G017082E0LogDown)) + ((q11EdgeS005G017082E0LogK : Rat) * L2.hi)) = N3.frac (20430421883832569284684238192650682579520928757598150917333904518021666306787835512900233778734741538179911110699603908142428053219973784284390710151169535315900242903) (67708603243799399667482356881612995646594210213851020024551855660759180144715036862121321548132270213115400981292321027340543478437371370578640896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6155327567618127242498396080146635967872200928531910911322895969159925467701366987465574686193842746646854634662938275212776679857942851870785536000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (331767089900 : Int) * 6155327567618127242498396080146635967872200928531910911322895969159925467701366987465574686193842746646854634662938275212776679857942851870785536000000000000000000000 ≤ (1857311066937905801916906524455118666546971097989509898913806093722889199823201033120148645056807370327558292393141100169376748427109598019823798711545753612616239387 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1857311066937905801916906524455118666546971097989509898913806093722889199823201033120148645056807370327558292393141100169376748427109598019823798711545753612616239387 : Int) * 1099511627776 < ((331767089900 : Int)+1) * 6155327567618127242498396080146635967872200928531910911322895969159925467701366987465574686193842746646854634662938275212776679857942851870785536000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082E0LogY) * q11EdgeS005G017082E0LogP6) / ((1 : Rat) - (q11EdgeS005G017082E0LogY ^ 2))))) + ((q11EdgeS005G017082E0LogK : Rat) * L2.lo))) = N3.frac (331767089900) 1099511627776 := root129_rdn_cert (331767089900 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (67708603243799399667482356881612995646594210213851020024551855660759180144715036862121321548132270213115400981292321027340543478437371370578640896000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((331767092297 : Int)-1) * 67708603243799399667482356881612995646594210213851020024551855660759180144715036862121321548132270213115400981292321027340543478437371370578640896000000000000000000000 < (20430421883832569284684238192650682579520928757598150917333904518021666306787835512900233778734741538179911110699603908142428053219973784284390710151169535315900242903 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (20430421883832569284684238192650682579520928757598150917333904518021666306787835512900233778734741538179911110699603908142428053219973784284390710151169535315900242903 : Int) * 1099511627776 ≤ (331767092297 : Int) * 67708603243799399667482356881612995646594210213851020024551855660759180144715036862121321548132270213115400981292321027340543478437371370578640896000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082E0LogY) * q11EdgeS005G017082E0LogP6) / ((1 : Rat) - (q11EdgeS005G017082E0LogY ^ 2))))) + ((q11EdgeS005G017082E0LogUp - q11EdgeS005G017082E0LogDown) / q11EdgeS005G017082E0LogDown)) + ((q11EdgeS005G017082E0LogK : Rat) * L2.hi))) = N3.frac (331767092297) 1099511627776 := root129_rup_cert (331767092297 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G017082E0LogPositive.lo = N3.frac (82941772475) (274877906944) := by simp only [q11EdgeS005G017082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G017082E0LogPositive.hi = N3.frac (331767092297) (1099511627776) := by simp only [q11EdgeS005G017082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (331767089900 : Int) * 274877906944 = (82941772475 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082E0LogY) * q11EdgeS005G017082E0LogP6) / ((1 : Rat) - (q11EdgeS005G017082E0LogY ^ 2))))) + ((q11EdgeS005G017082E0LogK : Rat) * L2.lo))) = q11EdgeS005G017082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (331767092297 : Int) * 1099511627776 = (331767092297 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G017082E0LogY * q11EdgeS005G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082E0LogY) * q11EdgeS005G017082E0LogP6) / ((1 : Rat) - (q11EdgeS005G017082E0LogY ^ 2))))) + ((q11EdgeS005G017082E0LogUp - q11EdgeS005G017082E0LogDown) / q11EdgeS005G017082E0LogDown)) + ((q11EdgeS005G017082E0LogK : Rat) * L2.hi))) = q11EdgeS005G017082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G017082E0LogValue : QI := ⟨((82941772475 : Rat) / 274877906944), ((331767092297 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G017082E0LogValue_exact : logI q11EdgeS005G017082E0LogArgument = q11EdgeS005G017082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082E0LogArgument q11EdgeS005G017082E0LogK q11EdgeS005G017082E0LogPositive q11EdgeS005G017082E0LogValue q11EdgeS005G017082E0LogK_exact q11EdgeS005G017082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082E0LogArgument = N3.frac (27898781938102251278402178197513006900733761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20631986582389615662979396202888244025000000 < (27898781938102251278402178197513006900733761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082E0LogPositive.lo = N3.frac (82941772475) (274877906944) := by simp only [q11EdgeS005G017082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082E0LogPositive.hi = N3.frac (331767092297) (1099511627776) := by simp only [q11EdgeS005G017082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082E0LogValue.lo = N3.frac (82941772475) (274877906944) := by simp only [q11EdgeS005G017082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082E0LogValue.hi = N3.frac (331767092297) (1099511627776) := by simp only [q11EdgeS005G017082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (82941772475 : Int) * 274877906944 = (82941772475 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082E0LogPositive.lo = q11EdgeS005G017082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (331767092297 : Int) * 1099511627776 = (331767092297 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082E0LogPositive.hi = q11EdgeS005G017082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082E0AtanMagnitude : Rat := ((2513504851553949835681 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082E0AtanReduced : Rat := ((2513504851553949835681 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082E0AtanRatio : Rat := ((381466107432899671362 : Rat) / 11804592042903949835681)
def q11EdgeS005G017082E0AtanDown : Rat := ((35530784901 : Rat) / 1099511627776)
def q11EdgeS005G017082E0AtanUp : Rat := ((17765392451 : Rat) / 549755813888)
def q11EdgeS005G017082E0AtanIndex : Nat := 2
theorem q11EdgeS005G017082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082E0AtanArgument = q11EdgeS005G017082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082E0AtanArgument = N3.frac (2513504851553949835681) (4645543595675000000000) := by simp only [q11EdgeS005G017082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4645543595675000000000 ≤ (2513504851553949835681 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G017082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082E0AtanMagnitude = N3.frac (2513504851553949835681) (4645543595675000000000) := by simp only [q11EdgeS005G017082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2513504851553949835681 : Int) * 4645543595675000000000 = (2513504851553949835681 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082E0AtanArgument = q11EdgeS005G017082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082E0AtanMagnitude = q11EdgeS005G017082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G017082E0AtanMagnitude = N3.frac (2513504851553949835681) (4645543595675000000000) := by simp only [q11EdgeS005G017082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2513504851553949835681 : Int) * 1 ≤ (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082E0AtanReduced = N3.frac (2513504851553949835681) (4645543595675000000000) := by simp only [q11EdgeS005G017082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2513504851553949835681 : Int) * 4645543595675000000000 = (2513504851553949835681 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082E0AtanMagnitude = q11EdgeS005G017082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082E0AtanIndex_exact : atIdx q11EdgeS005G017082E0AtanReduced = q11EdgeS005G017082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G017082E0AtanReduced = N3.frac (2513504851553949835681) (4645543595675000000000) := by simp only [q11EdgeS005G017082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4645543595675000000000 ≤ (2513504851553949835681 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4645543595675000000000 ≤ (2513504851553949835681 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (2513504851553949835681 : Int) * 8 < (5 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G017082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G017082E0AtanIndex]
theorem q11EdgeS005G017082E0AtanRatio_exact : (q11EdgeS005G017082E0AtanReduced - (q11EdgeS005G017082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082E0AtanReduced * ((q11EdgeS005G017082E0AtanIndex : Rat) / 4)) = q11EdgeS005G017082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G017082E0AtanReduced = N3.frac (2513504851553949835681) (4645543595675000000000) := by simp only [q11EdgeS005G017082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G017082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G017082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G017082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2513504851553949835681 : Int) * 2 - (1 : Int) * 4645543595675000000000) * (4645543595675000000000 : Int) = (190733053716449835681 : Int) * 4645543595675000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082E0AtanReduced - ((q11EdgeS005G017082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (190733053716449835681) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2513504851553949835681 : Int) * (1 : Int) * (9291087191350000000000 : Int) = (2513504851553949835681 : Int) * 4645543595675000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082E0AtanReduced * ((q11EdgeS005G017082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (2513504851553949835681) (9291087191350000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9291087191350000000000 + (2513504851553949835681 : Int) * 1) * (9291087191350000000000 : Int) = (11804592042903949835681 : Int) * 1 * 9291087191350000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082E0AtanReduced * ((q11EdgeS005G017082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11804592042903949835681) (9291087191350000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11804592042903949835681 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11804592042903949835681 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (190733053716449835681 : Int) * 9291087191350000000000 * (11804592042903949835681 : Int) = (381466107432899671362 : Int) * 4645543595675000000000 * (11804592042903949835681 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082E0AtanReduced - ((q11EdgeS005G017082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082E0AtanReduced * ((q11EdgeS005G017082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (381466107432899671362) (11804592042903949835681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082E0AtanRatio = N3.frac (381466107432899671362) (11804592042903949835681) := by simp only [q11EdgeS005G017082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (11804592042903949835681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11804592042903949835681 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (381466107432899671362 : Int) * 11804592042903949835681 = (381466107432899671362 : Int) * 11804592042903949835681 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082E0AtanReduced - ((q11EdgeS005G017082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082E0AtanReduced * ((q11EdgeS005G017082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082E0AtanDown_exact : rdn q11EdgeS005G017082E0AtanRatio = q11EdgeS005G017082E0AtanDown := by
  have hBridge1 : q11EdgeS005G017082E0AtanRatio = N3.frac (381466107432899671362) (11804592042903949835681) := by simp only [q11EdgeS005G017082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11804592042903949835681 : Nat) := by decide +kernel
  have hInt3 : (35530784901 : Int) * 11804592042903949835681 ≤ (381466107432899671362 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (381466107432899671362 : Int) * 1099511627776 < ((35530784901 : Int)+1) * 11804592042903949835681 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082E0AtanRatio) = N3.frac (35530784901) 1099511627776 := root129_rdn_cert (35530784901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (35530784901 : Int) * 1099511627776 = (35530784901 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082E0AtanRatio) = q11EdgeS005G017082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082E0AtanUp_exact : rup q11EdgeS005G017082E0AtanRatio = q11EdgeS005G017082E0AtanUp := by
  have hBridge1 : q11EdgeS005G017082E0AtanRatio = N3.frac (381466107432899671362) (11804592042903949835681) := by simp only [q11EdgeS005G017082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11804592042903949835681 : Nat) := by decide +kernel
  have hInt3 : ((35530784902 : Int)-1) * 11804592042903949835681 < (381466107432899671362 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (381466107432899671362 : Int) * 1099511627776 ≤ (35530784902 : Int) * 11804592042903949835681 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082E0AtanRatio) = N3.frac (35530784902) 1099511627776 := root129_rup_cert (35530784902 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082E0AtanUp = N3.frac (17765392451) (549755813888) := by simp only [q11EdgeS005G017082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (35530784902 : Int) * 549755813888 = (17765392451 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082E0AtanRatio) = q11EdgeS005G017082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082E0AtanH0 : Rat := ((993820362685436836800043220112539656263512242533458075445751551835239461914808318197478832372292756629405882147914501737717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G017082E0AtanH1 : Rat := ((821840139830483793058888135139930836005962457256707258219552961537390992647292160640210750930201929 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G017082E0AtanH2 : Rat := ((135945828408594167903190854565334727786697687546521852546284486961654868677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G017082E0AtanH3 : Rat := ((16063471743914433716473678537419710949101714433815 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G017082E0AtanH4 : Rat := ((13286822085679790755549727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G017082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082E0AtanP1 : Rat := ((1262436675681129579801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G017082E0AtanP2 : Rat := ((1593746360104821549400180707829886827199601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G017082E0AtanP3 : Rat := ((2012003856729631356860682709448943640873801412966524326684859401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G017082E0AtanP4 : Rat := ((2540027460347367525623183930110865784632061104767464262170056462555234410151894559201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G017082E0AtanP5 : Rat := ((3206623823179712840800113255866826153502315082730208174998113135858667191342435316808117126367635248299001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G017082E0AtanP6 : Rat := ((4048159519494910943456773249321965402632283553794822927283167324592958953165205237116788830459647401304169242381609851138078801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G017082E0AtanH6_exact : hsum (-q11EdgeS005G017082E0AtanDown ^ 2) 6 0 = q11EdgeS005G017082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge8 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (-1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082E0AtanH5_exact : hsum (-q11EdgeS005G017082E0AtanDown ^ 2) 5 1 = q11EdgeS005G017082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge8 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (-1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1262436675681129579801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH6)) = q11EdgeS005G017082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082E0AtanDown ^ 2) 5 0 q11EdgeS005G017082E0AtanH6 q11EdgeS005G017082E0AtanH5 q11EdgeS005G017082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_30444564e7ff6b6e : q11EdgeS005G017082E0AtanH4 = N3.frac (13286822085679790755549727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanH4_exact : hsum (-q11EdgeS005G017082E0AtanDown ^ 2) 4 2 = q11EdgeS005G017082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge8 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (-1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E0AtanH4 = N3.frac (13286822085679790755549727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_30444564e7ff6b6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1262436675681129579801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1262436675681129579801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH5) = N3.frac (-1262436675681129579801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1262436675681129579801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286822085679790755549727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH5)) = N3.frac (13286822085679790755549727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286822085679790755549727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286822085679790755549727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH5)) = q11EdgeS005G017082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082E0AtanDown ^ 2) 4 1 q11EdgeS005G017082E0AtanH5 q11EdgeS005G017082E0AtanH4 q11EdgeS005G017082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bc90597af378cf34 : q11EdgeS005G017082E0AtanH3 = N3.frac (16063471743914433716473678537419710949101714433815) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanH3_exact : hsum (-q11EdgeS005G017082E0AtanDown ^ 2) 3 3 = q11EdgeS005G017082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge8 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (-1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E0AtanH3 = N3.frac (16063471743914433716473678537419710949101714433815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc90597af378cf34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082E0AtanH4 = N3.frac (13286822085679790755549727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_30444564e7ff6b6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1262436675681129579801 : Int) * (13286822085679790755549727 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1863752389356911966693517494200323873363362703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH4) = N3.frac (-1863752389356911966693517494200323873363362703) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1863752389356911966693517494200323873363362703 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16063471743914433716473678537419710949101714433815 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH4)) = N3.frac (16063471743914433716473678537419710949101714433815) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16063471743914433716473678537419710949101714433815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16063471743914433716473678537419710949101714433815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH4)) = q11EdgeS005G017082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082E0AtanDown ^ 2) 3 2 q11EdgeS005G017082E0AtanH4 q11EdgeS005G017082E0AtanH3 q11EdgeS005G017082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4b9d614cba341cb5 : q11EdgeS005G017082E0AtanH2 = N3.frac (135945828408594167903190854565334727786697687546521852546284486961654868677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanH2_exact : hsum (-q11EdgeS005G017082E0AtanDown ^ 2) 2 4 = q11EdgeS005G017082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge8 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (-1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E0AtanH2 = N3.frac (135945828408594167903190854565334727786697687546521852546284486961654868677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b9d614cba341cb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082E0AtanH3 = N3.frac (16063471743914433716473678537419710949101714433815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc90597af378cf34
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1262436675681129579801 : Int) * (16063471743914433716473678537419710949101714433815 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-20279115868285094944610598373999586403714502580161445815838107575370815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH3) = N3.frac (-20279115868285094944610598373999586403714502580161445815838107575370815) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-20279115868285094944610598373999586403714502580161445815838107575370815 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135945828408594167903190854565334727786697687546521852546284486961654868677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH3)) = N3.frac (135945828408594167903190854565334727786697687546521852546284486961654868677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135945828408594167903190854565334727786697687546521852546284486961654868677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135945828408594167903190854565334727786697687546521852546284486961654868677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH3)) = q11EdgeS005G017082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082E0AtanDown ^ 2) 2 3 q11EdgeS005G017082E0AtanH3 q11EdgeS005G017082E0AtanH2 q11EdgeS005G017082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c41694d2f09d0143 : q11EdgeS005G017082E0AtanH1 = N3.frac (821840139830483793058888135139930836005962457256707258219552961537390992647292160640210750930201929) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanH1_exact : hsum (-q11EdgeS005G017082E0AtanDown ^ 2) 1 5 = q11EdgeS005G017082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge8 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (-1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E0AtanH1 = N3.frac (821840139830483793058888135139930836005962457256707258219552961537390992647292160640210750930201929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c41694d2f09d0143
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082E0AtanH2 = N3.frac (135945828408594167903190854565334727786697687546521852546284486961654868677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b9d614cba341cb5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1262436675681129579801 : Int) * (135945828408594167903190854565334727786697687546521852546284486961654868677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-171622999688862887731740578448909372026261283534686070019352491387867259418150372876550846793277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH2) = N3.frac (-171622999688862887731740578448909372026261283534686070019352491387867259418150372876550846793277) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-171622999688862887731740578448909372026261283534686070019352491387867259418150372876550846793277 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821840139830483793058888135139930836005962457256707258219552961537390992647292160640210750930201929 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH2)) = N3.frac (821840139830483793058888135139930836005962457256707258219552961537390992647292160640210750930201929) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821840139830483793058888135139930836005962457256707258219552961537390992647292160640210750930201929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821840139830483793058888135139930836005962457256707258219552961537390992647292160640210750930201929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH2)) = q11EdgeS005G017082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082E0AtanDown ^ 2) 1 4 q11EdgeS005G017082E0AtanH2 q11EdgeS005G017082E0AtanH1 q11EdgeS005G017082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5d224c7a80899a89 : q11EdgeS005G017082E0AtanH0 = N3.frac (993820362685436836800043220112539656263512242533458075445751551835239461914808318197478832372292756629405882147914501737717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanH0_exact : hsum (-q11EdgeS005G017082E0AtanDown ^ 2) 0 6 = q11EdgeS005G017082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge8 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (-1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082E0AtanH0 = N3.frac (993820362685436836800043220112539656263512242533458075445751551835239461914808318197478832372292756629405882147914501737717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d224c7a80899a89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082E0AtanH1 = N3.frac (821840139830483793058888135139930836005962457256707258219552961537390992647292160640210750930201929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c41694d2f09d0143
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1262436675681129579801 : Int) * (821840139830483793058888135139930836005962457256707258219552961537390992647292160640210750930201929 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-345840378022970217485661108619915353424487705792976994052300432909872561675541734934628640560308473416839061593283212043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH1) = N3.frac (-345840378022970217485661108619915353424487705792976994052300432909872561675541734934628640560308473416839061593283212043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-345840378022970217485661108619915353424487705792976994052300432909872561675541734934628640560308473416839061593283212043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993820362685436836800043220112539656263512242533458075445751551835239461914808318197478832372292756629405882147914501737717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH1)) = N3.frac (993820362685436836800043220112539656263512242533458075445751551835239461914808318197478832372292756629405882147914501737717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993820362685436836800043220112539656263512242533458075445751551835239461914808318197478832372292756629405882147914501737717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993820362685436836800043220112539656263512242533458075445751551835239461914808318197478832372292756629405882147914501737717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082E0AtanDown ^ 2)) * q11EdgeS005G017082E0AtanH1)) = q11EdgeS005G017082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082E0AtanDown ^ 2) 0 5 q11EdgeS005G017082E0AtanH1 q11EdgeS005G017082E0AtanH0 q11EdgeS005G017082E0AtanH1_exact hBridge33
theorem q11EdgeS005G017082E0AtanP0_exact : (q11EdgeS005G017082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G017082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8b80db3c2b84208 : q11EdgeS005G017082E0AtanP1 = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanP1_exact : (q11EdgeS005G017082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G017082E0AtanP1 = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8b80db3c2b84208
  have hBridge2 : q11EdgeS005G017082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge10 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1262436675681129579801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082E0AtanP0 * (q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1262436675681129579801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1262436675681129579801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082E0AtanP0 * (q11EdgeS005G017082E0AtanDown ^ 2)) = q11EdgeS005G017082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E0AtanDown ^ 2) 0 q11EdgeS005G017082E0AtanP0 q11EdgeS005G017082E0AtanP1 q11EdgeS005G017082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4b77e18b236c3cb3 : q11EdgeS005G017082E0AtanP2 = N3.frac (1593746360104821549400180707829886827199601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanP2_exact : (q11EdgeS005G017082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G017082E0AtanP2 = N3.frac (1593746360104821549400180707829886827199601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b77e18b236c3cb3
  have hBridge2 : q11EdgeS005G017082E0AtanP1 = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8b80db3c2b84208
  have hBridge3 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge10 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1262436675681129579801 : Int) * (1262436675681129579801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1593746360104821549400180707829886827199601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082E0AtanP1 * (q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (1593746360104821549400180707829886827199601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1593746360104821549400180707829886827199601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1593746360104821549400180707829886827199601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082E0AtanP1 * (q11EdgeS005G017082E0AtanDown ^ 2)) = q11EdgeS005G017082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E0AtanDown ^ 2) 1 q11EdgeS005G017082E0AtanP1 q11EdgeS005G017082E0AtanP2 q11EdgeS005G017082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_044b9a7611b4d88c : q11EdgeS005G017082E0AtanP3 = N3.frac (2012003856729631356860682709448943640873801412966524326684859401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanP3_exact : (q11EdgeS005G017082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G017082E0AtanP3 = N3.frac (2012003856729631356860682709448943640873801412966524326684859401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_044b9a7611b4d88c
  have hBridge2 : q11EdgeS005G017082E0AtanP2 = N3.frac (1593746360104821549400180707829886827199601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b77e18b236c3cb3
  have hBridge3 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge10 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1593746360104821549400180707829886827199601 : Int) * (1262436675681129579801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2012003856729631356860682709448943640873801412966524326684859401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082E0AtanP2 * (q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (2012003856729631356860682709448943640873801412966524326684859401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2012003856729631356860682709448943640873801412966524326684859401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2012003856729631356860682709448943640873801412966524326684859401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082E0AtanP2 * (q11EdgeS005G017082E0AtanDown ^ 2)) = q11EdgeS005G017082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E0AtanDown ^ 2) 2 q11EdgeS005G017082E0AtanP2 q11EdgeS005G017082E0AtanP3 q11EdgeS005G017082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2e772c9ce94d8afe : q11EdgeS005G017082E0AtanP4 = N3.frac (2540027460347367525623183930110865784632061104767464262170056462555234410151894559201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanP4_exact : (q11EdgeS005G017082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G017082E0AtanP4 = N3.frac (2540027460347367525623183930110865784632061104767464262170056462555234410151894559201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e772c9ce94d8afe
  have hBridge2 : q11EdgeS005G017082E0AtanP3 = N3.frac (2012003856729631356860682709448943640873801412966524326684859401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_044b9a7611b4d88c
  have hBridge3 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge10 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2012003856729631356860682709448943640873801412966524326684859401 : Int) * (1262436675681129579801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2540027460347367525623183930110865784632061104767464262170056462555234410151894559201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082E0AtanP3 * (q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (2540027460347367525623183930110865784632061104767464262170056462555234410151894559201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2540027460347367525623183930110865784632061104767464262170056462555234410151894559201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2540027460347367525623183930110865784632061104767464262170056462555234410151894559201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082E0AtanP3 * (q11EdgeS005G017082E0AtanDown ^ 2)) = q11EdgeS005G017082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E0AtanDown ^ 2) 3 q11EdgeS005G017082E0AtanP3 q11EdgeS005G017082E0AtanP4 q11EdgeS005G017082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ebad110ee944bc7b : q11EdgeS005G017082E0AtanP5 = N3.frac (3206623823179712840800113255866826153502315082730208174998113135858667191342435316808117126367635248299001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanP5_exact : (q11EdgeS005G017082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G017082E0AtanP5 = N3.frac (3206623823179712840800113255866826153502315082730208174998113135858667191342435316808117126367635248299001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebad110ee944bc7b
  have hBridge2 : q11EdgeS005G017082E0AtanP4 = N3.frac (2540027460347367525623183930110865784632061104767464262170056462555234410151894559201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e772c9ce94d8afe
  have hBridge3 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge10 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2540027460347367525623183930110865784632061104767464262170056462555234410151894559201 : Int) * (1262436675681129579801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3206623823179712840800113255866826153502315082730208174998113135858667191342435316808117126367635248299001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082E0AtanP4 * (q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (3206623823179712840800113255866826153502315082730208174998113135858667191342435316808117126367635248299001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3206623823179712840800113255866826153502315082730208174998113135858667191342435316808117126367635248299001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3206623823179712840800113255866826153502315082730208174998113135858667191342435316808117126367635248299001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082E0AtanP4 * (q11EdgeS005G017082E0AtanDown ^ 2)) = q11EdgeS005G017082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E0AtanDown ^ 2) 4 q11EdgeS005G017082E0AtanP4 q11EdgeS005G017082E0AtanP5 q11EdgeS005G017082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9db1704009bdd7b4 : q11EdgeS005G017082E0AtanP6 = N3.frac (4048159519494910943456773249321965402632283553794822927283167324592958953165205237116788830459647401304169242381609851138078801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanP6_exact : (q11EdgeS005G017082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G017082E0AtanP6 = N3.frac (4048159519494910943456773249321965402632283553794822927283167324592958953165205237116788830459647401304169242381609851138078801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9db1704009bdd7b4
  have hBridge2 : q11EdgeS005G017082E0AtanP5 = N3.frac (3206623823179712840800113255866826153502315082730208174998113135858667191342435316808117126367635248299001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebad110ee944bc7b
  have hBridge3 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35530784901 : Int) * (35530784901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1262436675681129579801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082E0AtanDown ^ 2) = (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanDown) := pow_two q11EdgeS005G017082E0AtanDown
  have hBridge10 : (q11EdgeS005G017082E0AtanDown ^ 2) = N3.frac (1262436675681129579801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3206623823179712840800113255866826153502315082730208174998113135858667191342435316808117126367635248299001 : Int) * (1262436675681129579801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4048159519494910943456773249321965402632283553794822927283167324592958953165205237116788830459647401304169242381609851138078801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082E0AtanP5 * (q11EdgeS005G017082E0AtanDown ^ 2)) = N3.frac (4048159519494910943456773249321965402632283553794822927283167324592958953165205237116788830459647401304169242381609851138078801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4048159519494910943456773249321965402632283553794822927283167324592958953165205237116788830459647401304169242381609851138078801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4048159519494910943456773249321965402632283553794822927283167324592958953165205237116788830459647401304169242381609851138078801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082E0AtanP5 * (q11EdgeS005G017082E0AtanDown ^ 2)) = q11EdgeS005G017082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082E0AtanDown ^ 2) 5 q11EdgeS005G017082E0AtanP5 q11EdgeS005G017082E0AtanP6 q11EdgeS005G017082E0AtanP5_exact hBridge19
def q11EdgeS005G017082E0AtanSeries : QI := ⟨((554952353829621442708230854898779151288637135798192705386920863830186294274649244390029509282786193461558835617767626880708357032921547407642756331590174908011 : Rat) / (5005 * 2 ^ 520)), ((554952353845245794313314795568568127033759392617620428638887519574445635959418894489462571608395306613478413453616399028523386634195321211662669304661774688661 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G017082E0AtanShifted : QI := ⟨((812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107 : Rat) / (477313995361328125 * 2 ^ 520)), ((162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G017082E0AtanPositive : QI := ⟨((812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107 : Rat) / (477313995361328125 * 2 ^ 520)), ((162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G017082E0AtanValue : QI := ⟨((545304362101 : Rat) / 1099511627776), ((545304362103 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bc092669a58c37bd : q11EdgeS005G017082E0AtanSeries.lo = N3.frac (554952353829621442708230854898779151288637135798192705386920863830186294274649244390029509282786193461558835617767626880708357032921547407642756331590174908011) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55e70026cf2fb56a : q11EdgeS005G017082E0AtanSeries.hi = N3.frac (554952353845245794313314795568568127033759392617620428638887519574445635959418894489462571608395306613478413453616399028523386634195321211662669304661774688661) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanSeries_exact : atser q11EdgeS005G017082E0AtanRatio = q11EdgeS005G017082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082E0AtanRatio q11EdgeS005G017082E0AtanDown q11EdgeS005G017082E0AtanUp q11EdgeS005G017082E0AtanH0 q11EdgeS005G017082E0AtanP6 q11EdgeS005G017082E0AtanSeries
    q11EdgeS005G017082E0AtanDown_exact q11EdgeS005G017082E0AtanUp_exact q11EdgeS005G017082E0AtanH0_exact q11EdgeS005G017082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082E0AtanDown = N3.frac (35530784901) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082E0AtanUp = N3.frac (17765392451) (549755813888) := by simp only [q11EdgeS005G017082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082E0AtanH0 = N3.frac (993820362685436836800043220112539656263512242533458075445751551835239461914808318197478832372292756629405882147914501737717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d224c7a80899a89
  have hBridge7 : q11EdgeS005G017082E0AtanP6 = N3.frac (4048159519494910943456773249321965402632283553794822927283167324592958953165205237116788830459647401304169242381609851138078801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9db1704009bdd7b4
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35530784901 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G017082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (35530784901 : Int) * (993820362685436836800043220112539656263512242533458075445751551835239461914808318197478832372292756629405882147914501737717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (35311217536810062973564176801322043539531330864236442174364428082544845113122035940520184433520569487999762170021706026981413445811017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanH0) = N3.frac (35311217536810062973564176801322043539531330864236442174364428082544845113122035940520184433520569487999762170021706026981413445811017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35530784901 : Int) * (4048159519494910943456773249321965402632283553794822927283167324592958953165205237116788830459647401304169242381609851138078801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (143834285132109196896113583713189596815491526148323715716681382528104071944035040397515325350901088776042064225561112578889707928718983701 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanP6) = N3.frac (143834285132109196896113583713189596815491526148323715716681382528104071944035040397515325350901088776042064225561112578889707928718983701) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (143834285132109196896113583713189596815491526148323715716681382528104071944035040397515325350901088776042064225561112578889707928718983701 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (143834285132109196896113583713189596815491526148323715716681382528104071944035040397515325350901088776042064225561112578889707928718983701 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanP6) / (13 : Rat)) = N3.frac (143834285132109196896113583713189596815491526148323715716681382528104071944035040397515325350901088776042064225561112578889707928718983701) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((35311217536810062973564176801322043539531330864236442174364428082544845113122035940520184433520569487999762170021706026981413445811017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (143834285132109196896113583713189596815491526148323715716681382528104071944035040397515325350901088776042064225561112578889707928718983701 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (554952353829621442708230854898779151288637135798192705386920863830186294274649244390029509282786193461558835617767626880708357032921547407642756331590174908011 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanH0) - ((q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanP6) / (13 : Rat))) = N3.frac (554952353829621442708230854898779151288637135798192705386920863830186294274649244390029509282786193461558835617767626880708357032921547407642756331590174908011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((35311217536810062973564176801322043539531330864236442174364428082544845113122035940520184433520569487999762170021706026981413445811017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (143834285132109196896113583713189596815491526148323715716681382528104071944035040397515325350901088776042064225561112578889707928718983701 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (554952353829621442818983254450503232898644595257348694934849338964395555376493908936669644679693174567645636137961465238260746486603604093387831436703792357781 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanH0) + ((q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanP6) / (13 : Rat))) = N3.frac (554952353829621442818983254450503232898644595257348694934849338964395555376493908936669644679693174567645636137961465238260746486603604093387831436703792357781) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((17765392451 : Int) * 1099511627776 - (35530784901 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G017082E0AtanUp - q11EdgeS005G017082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((554952353829621442818983254450503232898644595257348694934849338964395555376493908936669644679693174567645636137961465238260746486603604093387831436703792357781 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (554952353845245794313314795568568127033759392617620428638887519574445635959418894489462571608395306613478413453616399028523386634195321211662669304661774688661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanH0) + ((q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G017082E0AtanUp - q11EdgeS005G017082E0AtanDown)) = N3.frac (554952353845245794313314795568568127033759392617620428638887519574445635959418894489462571608395306613478413453616399028523386634195321211662669304661774688661) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G017082E0AtanSeries.lo = N3.frac (554952353829621442708230854898779151288637135798192705386920863830186294274649244390029509282786193461558835617767626880708357032921547407642756331590174908011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc092669a58c37bd
  have hBridge52 : q11EdgeS005G017082E0AtanSeries.hi = N3.frac (554952353845245794313314795568568127033759392617620428638887519574445635959418894489462571608395306613478413453616399028523386634195321211662669304661774688661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55e70026cf2fb56a
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (554952353829621442708230854898779151288637135798192705386920863830186294274649244390029509282786193461558835617767626880708357032921547407642756331590174908011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (554952353829621442708230854898779151288637135798192705386920863830186294274649244390029509282786193461558835617767626880708357032921547407642756331590174908011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanH0) - ((q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanP6) / (13 : Rat))) = q11EdgeS005G017082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (554952353845245794313314795568568127033759392617620428638887519574445635959418894489462571608395306613478413453616399028523386634195321211662669304661774688661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (554952353845245794313314795568568127033759392617620428638887519574445635959418894489462571608395306613478413453616399028523386634195321211662669304661774688661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanH0) + ((q11EdgeS005G017082E0AtanDown * q11EdgeS005G017082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G017082E0AtanUp - q11EdgeS005G017082E0AtanDown)) = q11EdgeS005G017082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3b90b2d38407649f : q11EdgeS005G017082E0AtanShifted.lo = N3.frac (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6919cca9670367d9 : q11EdgeS005G017082E0AtanShifted.hi = N3.frac (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanShifted_exact : atanS q11EdgeS005G017082E0AtanReduced = q11EdgeS005G017082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082E0AtanReduced q11EdgeS005G017082E0AtanRatio q11EdgeS005G017082E0AtanIndex q11EdgeS005G017082E0AtanSeries q11EdgeS005G017082E0AtanShifted
    q11EdgeS005G017082E0AtanIndex_exact q11EdgeS005G017082E0AtanRatio_exact q11EdgeS005G017082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082E0AtanSeries.lo = N3.frac (554952353829621442708230854898779151288637135798192705386920863830186294274649244390029509282786193461558835617767626880708357032921547407642756331590174908011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc092669a58c37bd
  have hBridge9 : q11EdgeS005G017082E0AtanSeries.hi = N3.frac (554952353845245794313314795568568127033759392617620428638887519574445635959418894489462571608395306613478413453616399028523386634195321211662669304661774688661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55e70026cf2fb56a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (554952353829621442708230854898779151288637135798192705386920863830186294274649244390029509282786193461558835617767626880708357032921547407642756331590174908011 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G017082E0AtanSeries.lo) = N3.frac (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (554952353845245794313314795568568127033759392617620428638887519574445635959418894489462571608395306613478413453616399028523386634195321211662669304661774688661 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G017082E0AtanSeries.hi) = N3.frac (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082E0AtanShifted.lo = N3.frac (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b90b2d38407649f
  have hBridge21 : q11EdgeS005G017082E0AtanShifted.hi = N3.frac (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6919cca9670367d9
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G017082E0AtanSeries.lo) = q11EdgeS005G017082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G017082E0AtanSeries.hi) = q11EdgeS005G017082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_85793a81beef3b9e : q11EdgeS005G017082E0AtanPositive.lo = N3.frac (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_685afa59f35676ef : q11EdgeS005G017082E0AtanPositive.hi = N3.frac (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082E0AtanPositive_exact : atanP q11EdgeS005G017082E0AtanMagnitude = q11EdgeS005G017082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082E0AtanMagnitude q11EdgeS005G017082E0AtanReduced q11EdgeS005G017082E0AtanShifted q11EdgeS005G017082E0AtanPositive
    q11EdgeS005G017082E0AtanReduced_exact q11EdgeS005G017082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082E0AtanMagnitude = N3.frac (2513504851553949835681) (4645543595675000000000) := by simp only [q11EdgeS005G017082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2513504851553949835681 : Int) * 1 ≤ (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082E0AtanShifted.lo = N3.frac (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b90b2d38407649f
  have hBridge10 : q11EdgeS005G017082E0AtanShifted.hi = N3.frac (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6919cca9670367d9
  have hBridge11 : q11EdgeS005G017082E0AtanPositive.lo = N3.frac (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85793a81beef3b9e
  have hBridge12 : q11EdgeS005G017082E0AtanPositive.hi = N3.frac (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_685afa59f35676ef
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G017082E0AtanShifted.lo = q11EdgeS005G017082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G017082E0AtanShifted.hi = q11EdgeS005G017082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G017082E0AtanValue_exact : atanI q11EdgeS005G017082E0AtanArgument = q11EdgeS005G017082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082E0AtanArgument q11EdgeS005G017082E0AtanMagnitude q11EdgeS005G017082E0AtanPositive q11EdgeS005G017082E0AtanValue
    q11EdgeS005G017082E0AtanMagnitude_exact q11EdgeS005G017082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082E0AtanArgument = N3.frac (2513504851553949835681) (4645543595675000000000) := by simp only [q11EdgeS005G017082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4645543595675000000000 ≤ (2513504851553949835681 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G017082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082E0AtanPositive.lo = N3.frac (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85793a81beef3b9e
  have hBridge10 : q11EdgeS005G017082E0AtanPositive.hi = N3.frac (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_685afa59f35676ef
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (545304362101 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1001717963684339347360791829652178636999360113954529229371764402768082821360394216619111019625949585242087240727162700813001343396279225428358488719364204747154686316518572032 rfl
  have hInt13 : (812533094870359446881591287113990803058731932077917647506325607259533596025461260757426147555688399913512261439833816867998868589472012391928149933018578931761268625220650107 : Int) * 1099511627776 < ((545304362101 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 636614035567679658580809613610034738685069230090024697764622926964032143740145398099965661583165445411931544678681114727111893504936413794832439339118483252845313683481427967 rfl
  have hBridge14 : (rdn q11EdgeS005G017082E0AtanPositive.lo) = N3.frac (545304362101) 1099511627776 := root129_rdn_cert (545304362101 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((545304362103 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 200343595419787048386150144231807287292244467973364165954542567914882489959989329062937644986260154036872512978175293161814947386958920499788011883169193245114619584822902783 rfl
  have hInt17 : (162506618974369900233371310264256783097038143304337971902734989493572139040598296442143129065238894342412311818160169710796995733666858736229750217241092393899841434581607809 : Int) * 1099511627776 ≤ (545304362103 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 127322804430616752802170144420635387844641400835546619472734898031540503060118593880877691255562852093931244102993469946207699993284207344850173728527344354885380415177097216 rfl
  have hBridge18 : (rup q11EdgeS005G017082E0AtanPositive.hi) = N3.frac (545304362103) 1099511627776 := root129_rup_cert (545304362103 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G017082E0AtanValue.lo = N3.frac (545304362101) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G017082E0AtanValue.hi = N3.frac (545304362103) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (545304362101 : Int) * 1099511627776 = (545304362101 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G017082E0AtanPositive.lo) = q11EdgeS005G017082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (545304362103 : Int) * 1099511627776 = (545304362103 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G017082E0AtanPositive.hi) = q11EdgeS005G017082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G017082E0 : EV := ⟨⟨((20535713633 : Rat) / 549755813888), ((41071427933 : Rat) / 1099511627776)⟩, ⟨((82941772475 : Rat) / 549755813888), ((331767092297 : Rat) / 2199023255552)⟩, ⟨((545304362101 : Rat) / 1099511627776), ((545304362103 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G017082E0AtU_exact : edge q11EdgeS005G017082E0U q11EdgeS005G017082Y = q11EdgeS005G017082E0 := by
  refine q11Edge082_exact q11EdgeS005G017082E0U q11EdgeS005G017082Y q11EdgeS005G017082E0LogArgument q11EdgeS005G017082E0AtanArgument q11EdgeS005G017082E0LogValue q11EdgeS005G017082E0AtanValue q11EdgeS005G017082E0
    q11EdgeS005G017082E0LogArgument_exact q11EdgeS005G017082E0AtanArgument_exact q11EdgeS005G017082E0LogValue_exact q11EdgeS005G017082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082E0U = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 4542244663422437845000 ≤ (2513504851553949835681 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G017082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082E0LogValue.lo = N3.frac (82941772475) (274877906944) := by simp only [q11EdgeS005G017082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082E0LogValue.hi = N3.frac (331767092297) (1099511627776) := by simp only [q11EdgeS005G017082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (82941772475 : Int) * (549755813888 : Int) = (82941772475 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.lo) = N3.frac (82941772475) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (331767092297 : Int) * (2199023255552 : Int) = (331767092297 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.hi) = N3.frac (331767092297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082E0AtanValue.lo = N3.frac (545304362101) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082E0AtanValue.hi = N3.frac (545304362103) (1099511627776) := by simp only [q11EdgeS005G017082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((82941772475 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-466814041413 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.lo) - (1 : Rat)) = N3.frac (-466814041413) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2497125411818226941039067791360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2513504851553949835681 : Int) * (-466814041413 : Int) * (2497125411818226941039067791360000 : Int) = (-1173339357865081955997314879057253 : Int) * 4542244663422437845000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1173339357865081955997314879057253) (2497125411818226941039067791360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (545304362101 : Int) * (15607033823863918381494173696 : Int) = (7916359959537317929728671875 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082E0AtanValue.lo) = N3.frac (7916359959537317929728671875) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2497125411818226941039067791360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2497125411818226941039067791360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1173339357865081955997314879057253 : Int) * 15607033823863918381494173696 + (7916359959537317929728671875 : Int) * 2497125411818226941039067791360000) * (2497125411818226941039067791360000 : Int) = (93278235660888912759272620942747 : Int) * 2497125411818226941039067791360000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082E0AtanValue.lo)) = N3.frac (93278235660888912759272620942747) (2497125411818226941039067791360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((331767092297 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1867256163255 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1867256163255) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1997700329454581552831254233088000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2513504851553949835681 : Int) * (-1867256163255 : Int) * (1997700329454581552831254233088000 : Int) = (-938671485087091338962888352020331 : Int) * 4542244663422437845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.hi) - (1 : Rat))) = N3.frac (-938671485087091338962888352020331) (1997700329454581552831254233088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (545304362103 : Int) * (15607033823863918381494173696 : Int) = (7916359959566352577201640625 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082E0AtanValue.hi) = N3.frac (7916359959566352577201640625) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1997700329454581552831254233088000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1997700329454581552831254233088000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-938671485087091338962888352020331 : Int) * 15607033823863918381494173696 + (7916359959566352577201640625 : Int) * 1997700329454581552831254233088000) * (1997700329454581552831254233088000 : Int) = (74622589737401790918921647979669 : Int) * 1997700329454581552831254233088000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082E0AtanValue.hi)) = N3.frac (74622589737401790918921647979669) (1997700329454581552831254233088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2497125411818226941039067791360000 : Nat) := by decide +kernel
  have hInt79 : (41071427266 : Int) * 2497125411818226941039067791360000 ≤ (93278235660888912759272620942747 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (93278235660888912759272620942747 : Int) * 1099511627776 < ((41071427266 : Int)+1) * 2497125411818226941039067791360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082E0AtanValue.lo))) = N3.frac (41071427266) 1099511627776 := root129_rdn_cert (41071427266 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1997700329454581552831254233088000 : Nat) := by decide +kernel
  have hInt83 : ((41071427933 : Int)-1) * 1997700329454581552831254233088000 < (74622589737401790918921647979669 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (74622589737401790918921647979669 : Int) * 1099511627776 ≤ (41071427933 : Int) * 1997700329454581552831254233088000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082E0AtanValue.hi))) = N3.frac (41071427933) 1099511627776 := root129_rup_cert (41071427933 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082E0.g.lo = N3.frac (20535713633) (549755813888) := by simp only [q11EdgeS005G017082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (41071427266 : Int) * 549755813888 = (20535713633 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082E0AtanValue.lo))) = q11EdgeS005G017082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082E0.g.hi = N3.frac (41071427933) (1099511627776) := by simp only [q11EdgeS005G017082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (41071427933 : Int) * 1099511627776 = (41071427933 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082E0AtanValue.hi))) = q11EdgeS005G017082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082E0.l.lo = N3.frac (82941772475) (549755813888) := by simp only [q11EdgeS005G017082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (82941772475 : Int) * 549755813888 = (82941772475 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.lo) = q11EdgeS005G017082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082E0.l.hi = N3.frac (331767092297) (2199023255552) := by simp only [q11EdgeS005G017082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (331767092297 : Int) * 2199023255552 = (331767092297 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082E0LogValue.hi) = q11EdgeS005G017082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082E0.a.lo = N3.frac (545304362101) (1099511627776) := by simp only [q11EdgeS005G017082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (545304362101 : Int) * 1099511627776 = (545304362101 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082E0AtanValue.lo = q11EdgeS005G017082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082E0.a.hi = N3.frac (545304362103) (1099511627776) := by simp only [q11EdgeS005G017082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (545304362103 : Int) * 1099511627776 = (545304362103 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082E0AtanValue.hi = q11EdgeS005G017082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082E0_exact : edge (q11EdgeS005G017082X) q11EdgeS005G017082Y = q11EdgeS005G017082E0 := by
  rw [q11EdgeS005G017082E0U_exact]
  exact q11EdgeS005G017082E0AtU_exact

end Li2Lean.P0.Q11Data
end
