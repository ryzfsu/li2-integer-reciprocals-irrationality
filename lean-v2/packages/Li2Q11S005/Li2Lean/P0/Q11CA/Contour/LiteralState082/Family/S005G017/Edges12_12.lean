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

def q11EdgeS005G017082F03U : Rat := ((18411361173532482293181 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082F03LogArgument : Rat := ((360559295561576391443954494515177296439098761 : Rat) / 20631986582389615662979396202888244025000000)
def q11EdgeS005G017082F03AtanArgument : Rat := ((18411361173532482293181 : Rat) / 4645543595675000000000)
theorem q11EdgeS005G017082F03U_exact : q11EdgeS005G017082X + frequencyEdge 3 = q11EdgeS005G017082F03U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 2 + (7 : Int) * 4542244663422437845000) * (4542244663422437845000 : Int) = (18411361173532482293181 : Int) * 4542244663422437845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X + frequencyEdge 3) = N3.frac (18411361173532482293181) (4542244663422437845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082F03U = N3.frac (18411361173532482293181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (18411361173532482293181 : Int) * 4542244663422437845000 = (18411361173532482293181 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X + frequencyEdge 3) = q11EdgeS005G017082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082F03LogArgument_exact : q11EdgeS005G017082F03U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082F03LogArgument := by
  have hBridge1 : q11EdgeS005G017082F03U = N3.frac (18411361173532482293181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18411361173532482293181 : Int) * (18411361173532482293181 : Int) * (20631986582389615662979396202888244025000000 : Int) = (338978220262259383565248869515177296439098761 : Int) * 4542244663422437845000 * 4542244663422437845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F03U * q11EdgeS005G017082F03U) = N3.frac (338978220262259383565248869515177296439098761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03U ^ 2) = (q11EdgeS005G017082F03U * q11EdgeS005G017082F03U) := pow_two q11EdgeS005G017082F03U
  have hBridge8 : (q11EdgeS005G017082F03U ^ 2) = N3.frac (338978220262259383565248869515177296439098761) (20631986582389615662979396202888244025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((338978220262259383565248869515177296439098761 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 20631986582389615662979396202888244025000000) * (20631986582389615662979396202888244025000000 : Int) = (360559295561576391443954494515177296439098761 : Int) * 20631986582389615662979396202888244025000000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082F03U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (360559295561576391443954494515177296439098761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082F03LogArgument = N3.frac (360559295561576391443954494515177296439098761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (360559295561576391443954494515177296439098761 : Int) * 20631986582389615662979396202888244025000000 = (360559295561576391443954494515177296439098761 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082F03U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082F03AtanArgument_exact : q11EdgeS005G017082F03U / q11EdgeS005G017082Y = q11EdgeS005G017082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G017082F03U = N3.frac (18411361173532482293181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (18411361173532482293181 : Int) * 908448932684487569 * (4645543595675000000000 : Int) = (18411361173532482293181 : Int) * 4542244663422437845000 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F03U / q11EdgeS005G017082Y) = N3.frac (18411361173532482293181) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082F03AtanArgument = N3.frac (18411361173532482293181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18411361173532482293181 : Int) * 4645543595675000000000 = (18411361173532482293181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082F03U / q11EdgeS005G017082Y) = q11EdgeS005G017082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082F03LogK : Int := 4
def q11EdgeS005G017082F03LogDown : Rat := ((300230979023 : Rat) / 274877906944)
def q11EdgeS005G017082F03LogUp : Rat := ((1200923916093 : Rat) / 1099511627776)
def q11EdgeS005G017082F03LogY : Rat := ((25353072079 : Rat) / 575108885967)
theorem q11EdgeS005G017082F03LogK_exact : logRed q11EdgeS005G017082F03LogArgument = q11EdgeS005G017082F03LogK := by
  have hBridge1 : q11EdgeS005G017082F03LogArgument = N3.frac (360559295561576391443954494515177296439098761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20631986582389615662979396202888244025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-9326095706197137815325865550523104636777159 : Int) * 360559295561576391443954494515177296439098761 + (162980451966580412242594609257846753990829662 : Int) * 20631986582389615662979396202888244025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082F03LogArgument.num = (360559295561576391443954494515177296439098761 : Int) ∧ q11EdgeS005G017082F03LogArgument.den = (20631986582389615662979396202888244025000000 : Nat) := N3.canonical hInt2 (-9326095706197137815325865550523104636777159) (162980451966580412242594609257846753990829662) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 360559295561576391443954494515177296439098761 := by decide +kernel
  have hInt6 : (360559295561576391443954494515177296439098761 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 360559295561576391443954494515177296439098761 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (360559295561576391443954494515177296439098761 : Int) * 1 * (660223570636467701215340678492423808800000000 : Int) = (360559295561576391443954494515177296439098761 : Int) * 20631986582389615662979396202888244025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082F03LogArgument / pow2z (5 : Int)) = N3.frac (360559295561576391443954494515177296439098761) (660223570636467701215340678492423808800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (360559295561576391443954494515177296439098761 : Int) * 3 ≤ (4 : Int) * 660223570636467701215340678492423808800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (660223570636467701215340678492423808800000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (360559295561576391443954494515177296439098761 : Int) * 3 < (2 : Int) * 660223570636467701215340678492423808800000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G017082F03LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 143 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 360559295561576391443954494515177296439098761 : Int) - (Nat.log2 20631986582389615662979396202888244025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G017082F03LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS005G017082F03LogDown_exact : rdn (q11EdgeS005G017082F03LogArgument / pow2z q11EdgeS005G017082F03LogK) = q11EdgeS005G017082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G017082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G017082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F03LogArgument = N3.frac (360559295561576391443954494515177296439098761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (330111785318233850607670339246211904400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (360559295561576391443954494515177296439098761 : Int) * 1 * (330111785318233850607670339246211904400000000 : Int) = (360559295561576391443954494515177296439098761 : Int) * 20631986582389615662979396202888244025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F03LogArgument / pow2z q11EdgeS005G017082F03LogK) = N3.frac (360559295561576391443954494515177296439098761) (330111785318233850607670339246211904400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (330111785318233850607670339246211904400000000 : Nat) := by decide +kernel
  have hInt17 : (1200923916092 : Int) * 330111785318233850607670339246211904400000000 ≤ (360559295561576391443954494515177296439098761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (360559295561576391443954494515177296439098761 : Int) * 1099511627776 < ((1200923916092 : Int)+1) * 330111785318233850607670339246211904400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082F03LogArgument / pow2z q11EdgeS005G017082F03LogK)) = N3.frac (1200923916092) 1099511627776 := root129_rdn_cert (1200923916092 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082F03LogDown = N3.frac (300230979023) (274877906944) := by simp only [q11EdgeS005G017082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1200923916092 : Int) * 274877906944 = (300230979023 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082F03LogArgument / pow2z q11EdgeS005G017082F03LogK)) = q11EdgeS005G017082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082F03LogUp_exact : rup (q11EdgeS005G017082F03LogArgument / pow2z q11EdgeS005G017082F03LogK) = q11EdgeS005G017082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G017082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G017082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F03LogArgument = N3.frac (360559295561576391443954494515177296439098761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (330111785318233850607670339246211904400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (360559295561576391443954494515177296439098761 : Int) * 1 * (330111785318233850607670339246211904400000000 : Int) = (360559295561576391443954494515177296439098761 : Int) * 20631986582389615662979396202888244025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F03LogArgument / pow2z q11EdgeS005G017082F03LogK) = N3.frac (360559295561576391443954494515177296439098761) (330111785318233850607670339246211904400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (330111785318233850607670339246211904400000000 : Nat) := by decide +kernel
  have hInt17 : ((1200923916093 : Int)-1) * 330111785318233850607670339246211904400000000 < (360559295561576391443954494515177296439098761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (360559295561576391443954494515177296439098761 : Int) * 1099511627776 ≤ (1200923916093 : Int) * 330111785318233850607670339246211904400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082F03LogArgument / pow2z q11EdgeS005G017082F03LogK)) = N3.frac (1200923916093) 1099511627776 := root129_rup_cert (1200923916093 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082F03LogUp = N3.frac (1200923916093) (1099511627776) := by simp only [q11EdgeS005G017082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1200923916093 : Int) * 1099511627776 = (1200923916093 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082F03LogArgument / pow2z q11EdgeS005G017082F03LogK)) = q11EdgeS005G017082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082F03LogY_exact : logCoordinate q11EdgeS005G017082F03LogDown = q11EdgeS005G017082F03LogY := by
  have hBridge1 : q11EdgeS005G017082F03LogDown = N3.frac (300230979023) (274877906944) := by simp only [q11EdgeS005G017082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((300230979023 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (25353072079 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082F03LogDown - (1 : Rat)) = N3.frac (25353072079) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((300230979023 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (575108885967 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082F03LogDown + (1 : Rat)) = N3.frac (575108885967) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25353072079 : Int) * 274877906944 * (575108885967 : Int) = (25353072079 : Int) * 274877906944 * (575108885967 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082F03LogDown - (1 : Rat)) / (q11EdgeS005G017082F03LogDown + (1 : Rat))) = N3.frac (25353072079) (575108885967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082F03LogDown = ((q11EdgeS005G017082F03LogDown - (1 : Rat)) / (q11EdgeS005G017082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082F03LogDown = N3.frac (25353072079) (575108885967) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25353072079 : Int) * 575108885967 = (25353072079 : Int) * 575108885967 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082F03LogDown = q11EdgeS005G017082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082F03LogH0 : Rat := ((72614572719470397345857362164201790357611979649617932481730041120275929078486164789285312808849710941362007766782196828 : Rat) / 72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565)
def q11EdgeS005G017082F03LogH1 : Rat := ((73219644314421419408939235822487092964013965984809510162903158930401206765317282397758116182943 : Rat) / 219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085)
def q11EdgeS005G017082F03LogH2 : Rat := ((132854188932465972477629897047032932786051821452050371399435513347106528 : Rat) / 663348730285465996940229881663676644328213936404482629502831531335132765)
def q11EdgeS005G017082F03LogH3 : Rat := ((57389269596655947865537692035939574535627919195 : Rat) / 401117622107198519931523379210064510346975012377)
def q11EdgeS005G017082F03LogH4 : Rat := ((134964353417586245526524 : Rat) / 1212750845966747301591993)
def q11EdgeS005G017082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082F03LogP1 : Rat := ((642778263842969382241 : Rat) / 330750230718203809525089)
def q11EdgeS005G017082F03LogP2 : Rat := ((413163896468981960268703434161773166182081 : Rat) / 109395715120145050890415467057290321003720457921)
def q11EdgeS005G017082F03LogP3 : Rat := ((265572772054928572370594410938521557019913508458982453093823521 : Rat) / 36182658015570872560376175363473271508811669258426325245608992618279969)
def q11EdgeS005G017082F03LogP4 : Rat := ((170704405345431643936613514511191117712128271328438495108046225228883195710045490561 : Rat) / 11967422486647932506171606585042963671145735246658971101380383535071461671136007089141931642241)
def q11EdgeS005G017082F03LogP5 : Rat := ((109725081298283054194666688060568888393101009856565480542968980612721744998055708391825424079213966527201 : Rat) / 3958227748561024025547493971471314882873577963750676622719185715678328103586351775469848779223361138935559240061684449)
def q11EdgeS005G017082F03LogP6 : Rat := ((70528897256939050455939886063972210664477534538905472174272153372397825795310741663970621738036245120067244644156879092837441 : Rat) / 1309184741071755113469803081340633861178802717537561775177397957045375781802210445604842872933757943397903631228739674534154302032616066640961)
theorem q11EdgeS005G017082F03LogH6_exact : hsum (q11EdgeS005G017082F03LogY ^ 2) 6 0 = q11EdgeS005G017082F03LogH6 := by
  have hBridge1 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge8 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082F03LogH5_exact : hsum (q11EdgeS005G017082F03LogY ^ 2) 5 1 = q11EdgeS005G017082F03LogH5 := by
  have hBridge1 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge8 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (642778263842969382241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 330750230718203809525089 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH6)) = q11EdgeS005G017082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F03LogY ^ 2) 5 0 q11EdgeS005G017082F03LogH6 q11EdgeS005G017082F03LogH5 q11EdgeS005G017082F03LogH6_exact hBridge32
theorem q11EdgeS005G017082F03LogH4_exact : hsum (q11EdgeS005G017082F03LogY ^ 2) 4 2 = q11EdgeS005G017082F03LogH4 := by
  have hBridge1 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge8 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F03LogH4 = N3.frac (134964353417586245526524) (1212750845966747301591993) := by simp only [q11EdgeS005G017082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3638252537900241904775979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (642778263842969382241 : Int) * (1 : Int) * (3638252537900241904775979 : Int) = (642778263842969382241 : Int) * 330750230718203809525089 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH5) = N3.frac (642778263842969382241) (3638252537900241904775979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3638252537900241904775979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1212750845966747301591993 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3638252537900241904775979 + (642778263842969382241 : Int) * 9) * (1212750845966747301591993 : Int) = (134964353417586245526524 : Int) * 9 * 3638252537900241904775979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH5)) = N3.frac (134964353417586245526524) (1212750845966747301591993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1212750845966747301591993 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1212750845966747301591993 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (134964353417586245526524 : Int) * 1212750845966747301591993 = (134964353417586245526524 : Int) * 1212750845966747301591993 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH5)) = q11EdgeS005G017082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F03LogY ^ 2) 4 1 q11EdgeS005G017082F03LogH5 q11EdgeS005G017082F03LogH4 q11EdgeS005G017082F03LogH5_exact hBridge32
theorem q11EdgeS005G017082F03LogH3_exact : hsum (q11EdgeS005G017082F03LogY ^ 2) 3 3 = q11EdgeS005G017082F03LogH3 := by
  have hBridge1 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge8 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F03LogH3 = N3.frac (57389269596655947865537692035939574535627919195) (401117622107198519931523379210064510346975012377) := by simp only [q11EdgeS005G017082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F03LogH4 = N3.frac (134964353417586245526524) (1212750845966747301591993) := by simp only [q11EdgeS005G017082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1212750845966747301591993 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (401117622107198519931523379210064510346975012377 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (642778263842969382241 : Int) * (134964353417586245526524 : Int) * (401117622107198519931523379210064510346975012377 : Int) = (86752152770445018177209291644644486060060284 : Int) * 330750230718203809525089 * 1212750845966747301591993 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH4) = N3.frac (86752152770445018177209291644644486060060284) (401117622107198519931523379210064510346975012377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (401117622107198519931523379210064510346975012377 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (401117622107198519931523379210064510346975012377 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 401117622107198519931523379210064510346975012377 + (86752152770445018177209291644644486060060284 : Int) * 7) * (401117622107198519931523379210064510346975012377 : Int) = (57389269596655947865537692035939574535627919195 : Int) * 7 * 401117622107198519931523379210064510346975012377 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH4)) = N3.frac (57389269596655947865537692035939574535627919195) (401117622107198519931523379210064510346975012377) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (401117622107198519931523379210064510346975012377 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (401117622107198519931523379210064510346975012377 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57389269596655947865537692035939574535627919195 : Int) * 401117622107198519931523379210064510346975012377 = (57389269596655947865537692035939574535627919195 : Int) * 401117622107198519931523379210064510346975012377 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH4)) = q11EdgeS005G017082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F03LogY ^ 2) 3 2 q11EdgeS005G017082F03LogH4 q11EdgeS005G017082F03LogH3 q11EdgeS005G017082F03LogH4_exact hBridge32
theorem q11EdgeS005G017082F03LogH2_exact : hsum (q11EdgeS005G017082F03LogY ^ 2) 2 4 = q11EdgeS005G017082F03LogH2 := by
  have hBridge1 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge8 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F03LogH2 = N3.frac (132854188932465972477629897047032932786051821452050371399435513347106528) (663348730285465996940229881663676644328213936404482629502831531335132765) := by simp only [q11EdgeS005G017082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F03LogH3 = N3.frac (57389269596655947865537692035939574535627919195) (401117622107198519931523379210064510346975012377) := by simp only [q11EdgeS005G017082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (401117622107198519931523379210064510346975012377 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132669746057093199388045976332735328865642787280896525900566306267026553 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (642778263842969382241 : Int) * (57389269596655947865537692035939574535627919195 : Int) * (132669746057093199388045976332735328865642787280896525900566306267026553 : Int) = (36888575074554617916784142859520784081806834230769099773841416015995 : Int) * 330750230718203809525089 * 401117622107198519931523379210064510346975012377 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH3) = N3.frac (36888575074554617916784142859520784081806834230769099773841416015995) (132669746057093199388045976332735328865642787280896525900566306267026553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (132669746057093199388045976332735328865642787280896525900566306267026553 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (663348730285465996940229881663676644328213936404482629502831531335132765 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 132669746057093199388045976332735328865642787280896525900566306267026553 + (36888575074554617916784142859520784081806834230769099773841416015995 : Int) * 5) * (663348730285465996940229881663676644328213936404482629502831531335132765 : Int) = (132854188932465972477629897047032932786051821452050371399435513347106528 : Int) * 5 * 132669746057093199388045976332735328865642787280896525900566306267026553 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH3)) = N3.frac (132854188932465972477629897047032932786051821452050371399435513347106528) (663348730285465996940229881663676644328213936404482629502831531335132765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (663348730285465996940229881663676644328213936404482629502831531335132765 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (663348730285465996940229881663676644328213936404482629502831531335132765 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (132854188932465972477629897047032932786051821452050371399435513347106528 : Int) * 663348730285465996940229881663676644328213936404482629502831531335132765 = (132854188932465972477629897047032932786051821452050371399435513347106528 : Int) * 663348730285465996940229881663676644328213936404482629502831531335132765 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH3)) = q11EdgeS005G017082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F03LogY ^ 2) 2 3 q11EdgeS005G017082F03LogH3 q11EdgeS005G017082F03LogH2 q11EdgeS005G017082F03LogH3_exact hBridge32
theorem q11EdgeS005G017082F03LogH1_exact : hsum (q11EdgeS005G017082F03LogY ^ 2) 1 5 = q11EdgeS005G017082F03LogH1 := by
  have hBridge1 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge8 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F03LogH1 = N3.frac (73219644314421419408939235822487092964013965984809510162903158930401206765317282397758116182943) (219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085) := by simp only [q11EdgeS005G017082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F03LogH2 = N3.frac (132854188932465972477629897047032932786051821452050371399435513347106528) (663348730285465996940229881663676644328213936404482629502831531335132765) := by simp only [q11EdgeS005G017082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (663348730285465996940229881663676644328213936404482629502831531335132765 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (642778263842969382241 : Int) * (132854188932465972477629897047032932786051821452050371399435513347106528 : Int) * (219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 : Int) = (85395784906276315668306691668981640345583921893575654467481771631163219486127964112978369248 : Int) * 330750230718203809525089 * 663348730285465996940229881663676644328213936404482629502831531335132765 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH2) = N3.frac (85395784906276315668306691668981640345583921893575654467481771631163219486127964112978369248) (219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 + (85395784906276315668306691668981640345583921893575654467481771631163219486127964112978369248 : Int) * 3) * (219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 : Int) = (73219644314421419408939235822487092964013965984809510162903158930401206765317282397758116182943 : Int) * 3 * 219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH2)) = N3.frac (73219644314421419408939235822487092964013965984809510162903158930401206765317282397758116182943) (219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (73219644314421419408939235822487092964013965984809510162903158930401206765317282397758116182943 : Int) * 219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 = (73219644314421419408939235822487092964013965984809510162903158930401206765317282397758116182943 : Int) * 219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH2)) = q11EdgeS005G017082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F03LogY ^ 2) 1 4 q11EdgeS005G017082F03LogH2 q11EdgeS005G017082F03LogH1 q11EdgeS005G017082F03LogH2_exact hBridge32
theorem q11EdgeS005G017082F03LogH0_exact : hsum (q11EdgeS005G017082F03LogY ^ 2) 0 6 = q11EdgeS005G017082F03LogH0 := by
  have hBridge1 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge8 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F03LogH0 = N3.frac (72614572719470397345857362164201790357611979649617932481730041120275929078486164789285312808849710941362007766782196828) (72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565) := by simp only [q11EdgeS005G017082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F03LogH1 = N3.frac (73219644314421419408939235822487092964013965984809510162903158930401206765317282397758116182943) (219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085) := by simp only [q11EdgeS005G017082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (642778263842969382241 : Int) * (73219644314421419408939235822487092964013965984809510162903158930401206765317282397758116182943 : Int) * (72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 : Int) = (47063995851623544153306020561017504929716980855527731878302999506580512736382239004751856421423394210088365651315263 : Int) * 330750230718203809525089 * 219402745588545429279812787392454333971005146188747803525307031476310130637493463300935413441085 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH1) = N3.frac (47063995851623544153306020561017504929716980855527731878302999506580512736382239004751856421423394210088365651315263) (72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 + (47063995851623544153306020561017504929716980855527731878302999506580512736382239004751856421423394210088365651315263 : Int) * 1) * (72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 : Int) = (72614572719470397345857362164201790357611979649617932481730041120275929078486164789285312808849710941362007766782196828 : Int) * 1 * 72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH1)) = N3.frac (72614572719470397345857362164201790357611979649617932481730041120275929078486164789285312808849710941362007766782196828) (72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72614572719470397345857362164201790357611979649617932481730041120275929078486164789285312808849710941362007766782196828 : Int) * 72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 = (72614572719470397345857362164201790357611979649617932481730041120275929078486164789285312808849710941362007766782196828 : Int) * 72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082F03LogY ^ 2) * q11EdgeS005G017082F03LogH1)) = q11EdgeS005G017082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F03LogY ^ 2) 0 5 q11EdgeS005G017082F03LogH1 q11EdgeS005G017082F03LogH0 q11EdgeS005G017082F03LogH1_exact hBridge32
theorem q11EdgeS005G017082F03LogP0_exact : (q11EdgeS005G017082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082F03LogP0 := by
  have hBridge1 : q11EdgeS005G017082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082F03LogP1_exact : (q11EdgeS005G017082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082F03LogP1 := by
  have hBridge1 : q11EdgeS005G017082F03LogP1 = N3.frac (642778263842969382241) (330750230718203809525089) := by simp only [q11EdgeS005G017082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge10 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (642778263842969382241 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 1 * 330750230718203809525089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F03LogP0 * (q11EdgeS005G017082F03LogY ^ 2)) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (642778263842969382241 : Int) * 330750230718203809525089 = (642778263842969382241 : Int) * 330750230718203809525089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F03LogP0 * (q11EdgeS005G017082F03LogY ^ 2)) = q11EdgeS005G017082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F03LogY ^ 2) 0 q11EdgeS005G017082F03LogP0 q11EdgeS005G017082F03LogP1 q11EdgeS005G017082F03LogP0_exact hBridge19
theorem q11EdgeS005G017082F03LogP2_exact : (q11EdgeS005G017082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082F03LogP2 := by
  have hBridge1 : q11EdgeS005G017082F03LogP2 = N3.frac (413163896468981960268703434161773166182081) (109395715120145050890415467057290321003720457921) := by simp only [q11EdgeS005G017082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F03LogP1 = N3.frac (642778263842969382241) (330750230718203809525089) := by simp only [q11EdgeS005G017082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge10 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge9.trans hBridge8
  have hInt11 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (109395715120145050890415467057290321003720457921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (642778263842969382241 : Int) * (642778263842969382241 : Int) * (109395715120145050890415467057290321003720457921 : Int) = (413163896468981960268703434161773166182081 : Int) * 330750230718203809525089 * 330750230718203809525089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F03LogP1 * (q11EdgeS005G017082F03LogY ^ 2)) = N3.frac (413163896468981960268703434161773166182081) (109395715120145050890415467057290321003720457921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109395715120145050890415467057290321003720457921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (109395715120145050890415467057290321003720457921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (413163896468981960268703434161773166182081 : Int) * 109395715120145050890415467057290321003720457921 = (413163896468981960268703434161773166182081 : Int) * 109395715120145050890415467057290321003720457921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F03LogP1 * (q11EdgeS005G017082F03LogY ^ 2)) = q11EdgeS005G017082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F03LogY ^ 2) 1 q11EdgeS005G017082F03LogP1 q11EdgeS005G017082F03LogP2 q11EdgeS005G017082F03LogP1_exact hBridge19
theorem q11EdgeS005G017082F03LogP3_exact : (q11EdgeS005G017082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082F03LogP3 := by
  have hBridge1 : q11EdgeS005G017082F03LogP3 = N3.frac (265572772054928572370594410938521557019913508458982453093823521) (36182658015570872560376175363473271508811669258426325245608992618279969) := by simp only [q11EdgeS005G017082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F03LogP2 = N3.frac (413163896468981960268703434161773166182081) (109395715120145050890415467057290321003720457921) := by simp only [q11EdgeS005G017082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge10 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge9.trans hBridge8
  have hInt11 : (109395715120145050890415467057290321003720457921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (36182658015570872560376175363473271508811669258426325245608992618279969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (413163896468981960268703434161773166182081 : Int) * (642778263842969382241 : Int) * (36182658015570872560376175363473271508811669258426325245608992618279969 : Int) = (265572772054928572370594410938521557019913508458982453093823521 : Int) * 109395715120145050890415467057290321003720457921 * 330750230718203809525089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F03LogP2 * (q11EdgeS005G017082F03LogY ^ 2)) = N3.frac (265572772054928572370594410938521557019913508458982453093823521) (36182658015570872560376175363473271508811669258426325245608992618279969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36182658015570872560376175363473271508811669258426325245608992618279969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (36182658015570872560376175363473271508811669258426325245608992618279969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (265572772054928572370594410938521557019913508458982453093823521 : Int) * 36182658015570872560376175363473271508811669258426325245608992618279969 = (265572772054928572370594410938521557019913508458982453093823521 : Int) * 36182658015570872560376175363473271508811669258426325245608992618279969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F03LogP2 * (q11EdgeS005G017082F03LogY ^ 2)) = q11EdgeS005G017082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F03LogY ^ 2) 2 q11EdgeS005G017082F03LogP2 q11EdgeS005G017082F03LogP3 q11EdgeS005G017082F03LogP2_exact hBridge19
theorem q11EdgeS005G017082F03LogP4_exact : (q11EdgeS005G017082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082F03LogP4 := by
  have hBridge1 : q11EdgeS005G017082F03LogP4 = N3.frac (170704405345431643936613514511191117712128271328438495108046225228883195710045490561) (11967422486647932506171606585042963671145735246658971101380383535071461671136007089141931642241) := by simp only [q11EdgeS005G017082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F03LogP3 = N3.frac (265572772054928572370594410938521557019913508458982453093823521) (36182658015570872560376175363473271508811669258426325245608992618279969) := by simp only [q11EdgeS005G017082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge10 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge9.trans hBridge8
  have hInt11 : (36182658015570872560376175363473271508811669258426325245608992618279969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11967422486647932506171606585042963671145735246658971101380383535071461671136007089141931642241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (265572772054928572370594410938521557019913508458982453093823521 : Int) * (642778263842969382241 : Int) * (11967422486647932506171606585042963671145735246658971101380383535071461671136007089141931642241 : Int) = (170704405345431643936613514511191117712128271328438495108046225228883195710045490561 : Int) * 36182658015570872560376175363473271508811669258426325245608992618279969 * 330750230718203809525089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F03LogP3 * (q11EdgeS005G017082F03LogY ^ 2)) = N3.frac (170704405345431643936613514511191117712128271328438495108046225228883195710045490561) (11967422486647932506171606585042963671145735246658971101380383535071461671136007089141931642241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11967422486647932506171606585042963671145735246658971101380383535071461671136007089141931642241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11967422486647932506171606585042963671145735246658971101380383535071461671136007089141931642241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (170704405345431643936613514511191117712128271328438495108046225228883195710045490561 : Int) * 11967422486647932506171606585042963671145735246658971101380383535071461671136007089141931642241 = (170704405345431643936613514511191117712128271328438495108046225228883195710045490561 : Int) * 11967422486647932506171606585042963671145735246658971101380383535071461671136007089141931642241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F03LogP3 * (q11EdgeS005G017082F03LogY ^ 2)) = q11EdgeS005G017082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F03LogY ^ 2) 3 q11EdgeS005G017082F03LogP3 q11EdgeS005G017082F03LogP4 q11EdgeS005G017082F03LogP3_exact hBridge19
theorem q11EdgeS005G017082F03LogP5_exact : (q11EdgeS005G017082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082F03LogP5 := by
  have hBridge1 : q11EdgeS005G017082F03LogP5 = N3.frac (109725081298283054194666688060568888393101009856565480542968980612721744998055708391825424079213966527201) (3958227748561024025547493971471314882873577963750676622719185715678328103586351775469848779223361138935559240061684449) := by simp only [q11EdgeS005G017082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F03LogP4 = N3.frac (170704405345431643936613514511191117712128271328438495108046225228883195710045490561) (11967422486647932506171606585042963671145735246658971101380383535071461671136007089141931642241) := by simp only [q11EdgeS005G017082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge10 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge9.trans hBridge8
  have hInt11 : (11967422486647932506171606585042963671145735246658971101380383535071461671136007089141931642241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3958227748561024025547493971471314882873577963750676622719185715678328103586351775469848779223361138935559240061684449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (170704405345431643936613514511191117712128271328438495108046225228883195710045490561 : Int) * (642778263842969382241 : Int) * (3958227748561024025547493971471314882873577963750676622719185715678328103586351775469848779223361138935559240061684449 : Int) = (109725081298283054194666688060568888393101009856565480542968980612721744998055708391825424079213966527201 : Int) * 11967422486647932506171606585042963671145735246658971101380383535071461671136007089141931642241 * 330750230718203809525089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F03LogP4 * (q11EdgeS005G017082F03LogY ^ 2)) = N3.frac (109725081298283054194666688060568888393101009856565480542968980612721744998055708391825424079213966527201) (3958227748561024025547493971471314882873577963750676622719185715678328103586351775469848779223361138935559240061684449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3958227748561024025547493971471314882873577963750676622719185715678328103586351775469848779223361138935559240061684449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3958227748561024025547493971471314882873577963750676622719185715678328103586351775469848779223361138935559240061684449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (109725081298283054194666688060568888393101009856565480542968980612721744998055708391825424079213966527201 : Int) * 3958227748561024025547493971471314882873577963750676622719185715678328103586351775469848779223361138935559240061684449 = (109725081298283054194666688060568888393101009856565480542968980612721744998055708391825424079213966527201 : Int) * 3958227748561024025547493971471314882873577963750676622719185715678328103586351775469848779223361138935559240061684449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F03LogP4 * (q11EdgeS005G017082F03LogY ^ 2)) = q11EdgeS005G017082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F03LogY ^ 2) 4 q11EdgeS005G017082F03LogP4 q11EdgeS005G017082F03LogP5 q11EdgeS005G017082F03LogP4_exact hBridge19
theorem q11EdgeS005G017082F03LogP6_exact : (q11EdgeS005G017082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082F03LogP6 := by
  have hBridge1 : q11EdgeS005G017082F03LogP6 = N3.frac (70528897256939050455939886063972210664477534538905472174272153372397825795310741663970621738036245120067244644156879092837441) (1309184741071755113469803081340633861178802717537561775177397957045375781802210445604842872933757943397903631228739674534154302032616066640961) := by simp only [q11EdgeS005G017082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F03LogP5 = N3.frac (109725081298283054194666688060568888393101009856565480542968980612721744998055708391825424079213966527201) (3958227748561024025547493971471314882873577963750676622719185715678328103586351775469848779223361138935559240061684449) := by simp only [q11EdgeS005G017082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge10 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge9.trans hBridge8
  have hInt11 : (3958227748561024025547493971471314882873577963750676622719185715678328103586351775469848779223361138935559240061684449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1309184741071755113469803081340633861178802717537561775177397957045375781802210445604842872933757943397903631228739674534154302032616066640961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (109725081298283054194666688060568888393101009856565480542968980612721744998055708391825424079213966527201 : Int) * (642778263842969382241 : Int) * (1309184741071755113469803081340633861178802717537561775177397957045375781802210445604842872933757943397903631228739674534154302032616066640961 : Int) = (70528897256939050455939886063972210664477534538905472174272153372397825795310741663970621738036245120067244644156879092837441 : Int) * 3958227748561024025547493971471314882873577963750676622719185715678328103586351775469848779223361138935559240061684449 * 330750230718203809525089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F03LogP5 * (q11EdgeS005G017082F03LogY ^ 2)) = N3.frac (70528897256939050455939886063972210664477534538905472174272153372397825795310741663970621738036245120067244644156879092837441) (1309184741071755113469803081340633861178802717537561775177397957045375781802210445604842872933757943397903631228739674534154302032616066640961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1309184741071755113469803081340633861178802717537561775177397957045375781802210445604842872933757943397903631228739674534154302032616066640961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1309184741071755113469803081340633861178802717537561775177397957045375781802210445604842872933757943397903631228739674534154302032616066640961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (70528897256939050455939886063972210664477534538905472174272153372397825795310741663970621738036245120067244644156879092837441 : Int) * 1309184741071755113469803081340633861178802717537561775177397957045375781802210445604842872933757943397903631228739674534154302032616066640961 = (70528897256939050455939886063972210664477534538905472174272153372397825795310741663970621738036245120067244644156879092837441 : Int) * 1309184741071755113469803081340633861178802717537561775177397957045375781802210445604842872933757943397903631228739674534154302032616066640961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F03LogP5 * (q11EdgeS005G017082F03LogY ^ 2)) = q11EdgeS005G017082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F03LogY ^ 2) 5 q11EdgeS005G017082F03LogP5 q11EdgeS005G017082F03LogP6 q11EdgeS005G017082F03LogP5_exact hBridge19
def q11EdgeS005G017082F03LogPositive : QI := ⟨((3145498045035 : Rat) / 1099511627776), ((3145498045037 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G017082F03LogPositive_exact : logPos q11EdgeS005G017082F03LogArgument q11EdgeS005G017082F03LogK = q11EdgeS005G017082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082F03LogArgument q11EdgeS005G017082F03LogK q11EdgeS005G017082F03LogDown q11EdgeS005G017082F03LogUp q11EdgeS005G017082F03LogY q11EdgeS005G017082F03LogH0 q11EdgeS005G017082F03LogP6 q11EdgeS005G017082F03LogPositive
    q11EdgeS005G017082F03LogDown_exact q11EdgeS005G017082F03LogUp_exact q11EdgeS005G017082F03LogY_exact q11EdgeS005G017082F03LogH0_exact q11EdgeS005G017082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F03LogDown = N3.frac (300230979023) (274877906944) := by simp only [q11EdgeS005G017082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082F03LogUp = N3.frac (1200923916093) (1099511627776) := by simp only [q11EdgeS005G017082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082F03LogY = N3.frac (25353072079) (575108885967) := by simp only [q11EdgeS005G017082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082F03LogH0 = N3.frac (72614572719470397345857362164201790357611979649617932481730041120275929078486164789285312808849710941362007766782196828) (72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565) := by simp only [q11EdgeS005G017082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082F03LogP6 = N3.frac (70528897256939050455939886063972210664477534538905472174272153372397825795310741663970621738036245120067244644156879092837441) (1309184741071755113469803081340633861178802717537561775177397957045375781802210445604842872933757943397903631228739674534154302032616066640961) := by simp only [q11EdgeS005G017082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (300230979023 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (575108885967 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 575108885967 ≤ (25353072079 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G017082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25353072079 : Int) * (72614572719470397345857362164201790357611979649617932481730041120275929078486164789285312808849710941362007766782196828 : Int) * (41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355 : Int) = (1841002496142520030616291995001815424437383706370644607020257083141989538295551784107022382538828670574665925343386858074249165412 : Int) * 575108885967 * 72567508723618773801704056143640772852682262668762404749851738120769348565749782550280560952428287547151919401130881565 := by decide +kernel
  have hBridge21 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogH0) = N3.frac (1841002496142520030616291995001815424437383706370644607020257083141989538295551784107022382538828670574665925343386858074249165412) (41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1841002496142520030616291995001815424437383706370644607020257083141989538295551784107022382538828670574665925343386858074249165412 : Int) * (41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355 : Int) = (3682004992285040061232583990003630848874767412741289214040514166283979076591103568214044765077657341149331850686773716148498330824 : Int) * 1 * 41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogH0)) = N3.frac (3682004992285040061232583990003630848874767412741289214040514166283979076591103568214044765077657341149331850686773716148498330824) (41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1309184741071755113469803081340633861178802717537561775177397957045375781802210445604842872933757943397903631228739674534154302032616066640961 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (752923777962772432917054126004675824752178960277899325999716252874187784741150920909891836153013267814405399959184465574791640334458269784508512480294287 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25353072079 : Int) * (70528897256939050455939886063972210664477534538905472174272153372397825795310741663970621738036245120067244644156879092837441 : Int) * (752923777962772432917054126004675824752178960277899325999716252874187784741150920909891836153013267814405399959184465574791640334458269784508512480294287 : Int) = (1788124215807561129119261745070935062029471418041082465801850753812945006451398733609595570262877178443576862790236061824395774302909839 : Int) * 575108885967 * 1309184741071755113469803081340633861178802717537561775177397957045375781802210445604842872933757943397903631228739674534154302032616066640961 := by decide +kernel
  have hBridge31 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogP6) = N3.frac (1788124215807561129119261745070935062029471418041082465801850753812945006451398733609595570262877178443576862790236061824395774302909839) (752923777962772432917054126004675824752178960277899325999716252874187784741150920909891836153013267814405399959184465574791640334458269784508512480294287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (575108885967 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (25353072079 : Int) * (25353072079 : Int) * (330750230718203809525089 : Int) = (642778263842969382241 : Int) * 575108885967 * 575108885967 := by decide +kernel
  have hBridge36 : (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) = N3.frac (642778263842969382241) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G017082F03LogY ^ 2) = (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogY) := pow_two q11EdgeS005G017082F03LogY
  have hBridge38 : (q11EdgeS005G017082F03LogY ^ 2) = N3.frac (642778263842969382241) (330750230718203809525089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 330750230718203809525089 - (642778263842969382241 : Int) * 1) * (330750230718203809525089 : Int) = (330107452454360840142848 : Int) * 1 * 330750230718203809525089 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G017082F03LogY ^ 2)) = N3.frac (330107452454360840142848) (330750230718203809525089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (752923777962772432917054126004675824752178960277899325999716252874187784741150920909891836153013267814405399959184465574791640334458269784508512480294287 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (330750230718203809525089 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (751460549841195301363864850092345895613855728032080049720854494930099124366321703771787639305688740696811345254100386735823109778094153225785766716637184 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (330107452454360840142848 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1788124215807561129119261745070935062029471418041082465801850753812945006451398733609595570262877178443576862790236061824395774302909839 : Int) * 330750230718203809525089 * (751460549841195301363864850092345895613855728032080049720854494930099124366321703771787639305688740696811345254100386735823109778094153225785766716637184 : Int) = (1788124215807561129119261745070935062029471418041082465801850753812945006451398733609595570262877178443576862790236061824395774302909839 : Int) * 752923777962772432917054126004675824752178960277899325999716252874187784741150920909891836153013267814405399959184465574791640334458269784508512480294287 * (330107452454360840142848 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogP6) / ((1 : Rat) - (q11EdgeS005G017082F03LogY ^ 2))) = N3.frac (1788124215807561129119261745070935062029471418041082465801850753812945006451398733609595570262877178443576862790236061824395774302909839) (751460549841195301363864850092345895613855728032080049720854494930099124366321703771787639305688740696811345254100386735823109778094153225785766716637184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (751460549841195301363864850092345895613855728032080049720854494930099124366321703771787639305688740696811345254100386735823109778094153225785766716637184 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (375730274920597650681932425046172947806927864016040024860427247465049562183160851885893819652844370348405672627050193367911554889047076612892883358318592 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1788124215807561129119261745070935062029471418041082465801850753812945006451398733609595570262877178443576862790236061824395774302909839 : Int) * (375730274920597650681932425046172947806927864016040024860427247465049562183160851885893819652844370348405672627050193367911554889047076612892883358318592 : Int) = (1788124215807561129119261745070935062029471418041082465801850753812945006451398733609595570262877178443576862790236061824395774302909839 : Int) * 1 * 751460549841195301363864850092345895613855728032080049720854494930099124366321703771787639305688740696811345254100386735823109778094153225785766716637184 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogP6) / ((1 : Rat) - (q11EdgeS005G017082F03LogY ^ 2)))) = N3.frac (1788124215807561129119261745070935062029471418041082465801850753812945006451398733609595570262877178443576862790236061824395774302909839) (375730274920597650681932425046172947806927864016040024860427247465049562183160851885893819652844370348405672627050193367911554889047076612892883358318592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G017082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G017082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G017082F03LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G017082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1200923916093 : Int) * 274877906944 - (300230979023 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G017082F03LogUp - q11EdgeS005G017082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1200923916092 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (300230979023 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1200923916092 : Int) = (1 : Int) * 1099511627776 * (300230979023 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G017082F03LogUp - q11EdgeS005G017082F03LogDown) / q11EdgeS005G017082F03LogDown) = N3.frac (1) (1200923916092) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (375730274920597650681932425046172947806927864016040024860427247465049562183160851885893819652844370348405672627050193367911554889047076612892883358318592 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((3682004992285040061232583990003630848874767412741289214040514166283979076591103568214044765077657341149331850686773716148498330824 : Int) * 375730274920597650681932425046172947806927864016040024860427247465049562183160851885893819652844370348405672627050193367911554889047076612892883358318592 - (1788124215807561129119261745070935062029471418041082465801850753812945006451398733609595570262877178443576862790236061824395774302909839 : Int) * 41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355) * (20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560 : Int) = (1823185931891179572707473607248108523449904037690597118778799610067810581398333276556432402564080684651885050678623439388745861107948427534489245922278983 : Int) * 41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355 * 375730274920597650681932425046172947806927864016040024860427247465049562183160851885893819652844370348405672627050193367911554889047076612892883358318592 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogP6) / ((1 : Rat) - (q11EdgeS005G017082F03LogY ^ 2))))) = N3.frac (1823185931891179572707473607248108523449904037690597118778799610067810581398333276556432402564080684651885050678623439388745861107948427534489245922278983) (20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G017082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1970783721984183386564853990320159161508658649528713356716489659364483444220909772274414070215839421192389678429390014194024612321623727198515757056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1823185931891179572707473607248108523449904037690597118778799610067810581398333276556432402564080684651885050678623439388745861107948427534489245922278983 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560) * (1970783721984183386564853990320159161508658649528713356716489659364483444220909772274414070215839421192389678429390014194024612321623727198515757056000000000000000000000 : Int) = (5638045281274868535029371994478455202326499860454530739304905269854308487051616663739720667491126217711480442149228356752002263807242664277475628009829970434450330469783 : Int) * 20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogP6) / ((1 : Rat) - (q11EdgeS005G017082F03LogY ^ 2))))) + ((q11EdgeS005G017082F03LogK : Rat) * L2.lo)) = N3.frac (5638045281274868535029371994478455202326499860454530739304905269854308487051616663739720667491126217711480442149228356752002263807242664277475628009829970434450330469783) (1970783721984183386564853990320159161508658649528713356716489659364483444220909772274414070215839421192389678429390014194024612321623727198515757056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (375730274920597650681932425046172947806927864016040024860427247465049562183160851885893819652844370348405672627050193367911554889047076612892883358318592 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((3682004992285040061232583990003630848874767412741289214040514166283979076591103568214044765077657341149331850686773716148498330824 : Int) * 375730274920597650681932425046172947806927864016040024860427247465049562183160851885893819652844370348405672627050193367911554889047076612892883358318592 + (1788124215807561129119261745070935062029471418041082465801850753812945006451398733609595570262877178443576862790236061824395774302909839 : Int) * 41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355) * (20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560 : Int) = (1823185931891179769401137346079832726568695995493453942020655594586881819601916195980383112217941381707397779595113068182200768033915228218024419242361273 : Int) * 41734219099440947101904585094994467006744992691252818926299182419054286158608666694564349572646872934700079350490155096807767498355 * 375730274920597650681932425046172947806927864016040024860427247465049562183160851885893819652844370348405672627050193367911554889047076612892883358318592 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogP6) / ((1 : Rat) - (q11EdgeS005G017082F03LogY ^ 2))))) = N3.frac (1823185931891179769401137346079832726568695995493453942020655594586881819601916195980383112217941381707397779595113068182200768033915228218024419242361273) (20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1200923916092 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1823185931891179769401137346079832726568695995493453942020655594586881819601916195980383112217941381707397779595113068182200768033915228218024419242361273 : Int) * 1200923916092 + (1 : Int) * 20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560) * (20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560 : Int) = (1823185931908387491592132300289683559109059223246566334502641823312283242590848323305168682680211938736072649554588689082580941254147907456828239286976953 : Int) * 20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560 * 1200923916092 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogP6) / ((1 : Rat) - (q11EdgeS005G017082F03LogY ^ 2))))) + ((q11EdgeS005G017082F03LogUp - q11EdgeS005G017082F03LogDown) / q11EdgeS005G017082F03LogDown)) = N3.frac (1823185931908387491592132300289683559109059223246566334502641823312283242590848323305168682680211938736072649554588689082580941254147907456828239286976953) (20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G017082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1970783721984183386564853990320159161508658649528713356716489659364483444220909772274414070215839421192389678429390014194024612321623727198515757056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1823185931908387491592132300289683559109059223246566334502641823312283242590848323305168682680211938736072649554588689082580941254147907456828239286976953 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560) * (1970783721984183386564853990320159161508658649528713356716489659364483444220909772274414070215839421192389678429390014194024612321623727198515757056000000000000000000000 : Int) = (5638045281276509610065165237269068998447065305311758757516400320601989290985886477390905434622590855610791912104633688475261648737295471366640317592682174457319100529257 : Int) * 20665165120632870787506283377539512129381032520882201367323498610577725920073846853724160080906440369162311994487760635235135518897589213709108584707522560 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogP6) / ((1 : Rat) - (q11EdgeS005G017082F03LogY ^ 2))))) + ((q11EdgeS005G017082F03LogUp - q11EdgeS005G017082F03LogDown) / q11EdgeS005G017082F03LogDown)) + ((q11EdgeS005G017082F03LogK : Rat) * L2.hi)) = N3.frac (5638045281276509610065165237269068998447065305311758757516400320601989290985886477390905434622590855610791912104633688475261648737295471366640317592682174457319100529257) (1970783721984183386564853990320159161508658649528713356716489659364483444220909772274414070215839421192389678429390014194024612321623727198515757056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1970783721984183386564853990320159161508658649528713356716489659364483444220909772274414070215839421192389678429390014194024612321623727198515757056000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3145498045035 : Int) * 1970783721984183386564853990320159161508658649528713356716489659364483444220909772274414070215839421192389678429390014194024612321623727198515757056000000000000000000000 ≤ (5638045281274868535029371994478455202326499860454530739304905269854308487051616663739720667491126217711480442149228356752002263807242664277475628009829970434450330469783 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (5638045281274868535029371994478455202326499860454530739304905269854308487051616663739720667491126217711480442149228356752002263807242664277475628009829970434450330469783 : Int) * 1099511627776 < ((3145498045035 : Int)+1) * 1970783721984183386564853990320159161508658649528713356716489659364483444220909772274414070215839421192389678429390014194024612321623727198515757056000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogP6) / ((1 : Rat) - (q11EdgeS005G017082F03LogY ^ 2))))) + ((q11EdgeS005G017082F03LogK : Rat) * L2.lo))) = N3.frac (3145498045035) 1099511627776 := root129_rdn_cert (3145498045035 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1970783721984183386564853990320159161508658649528713356716489659364483444220909772274414070215839421192389678429390014194024612321623727198515757056000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3145498045037 : Int)-1) * 1970783721984183386564853990320159161508658649528713356716489659364483444220909772274414070215839421192389678429390014194024612321623727198515757056000000000000000000000 < (5638045281276509610065165237269068998447065305311758757516400320601989290985886477390905434622590855610791912104633688475261648737295471366640317592682174457319100529257 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (5638045281276509610065165237269068998447065305311758757516400320601989290985886477390905434622590855610791912104633688475261648737295471366640317592682174457319100529257 : Int) * 1099511627776 ≤ (3145498045037 : Int) * 1970783721984183386564853990320159161508658649528713356716489659364483444220909772274414070215839421192389678429390014194024612321623727198515757056000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogP6) / ((1 : Rat) - (q11EdgeS005G017082F03LogY ^ 2))))) + ((q11EdgeS005G017082F03LogUp - q11EdgeS005G017082F03LogDown) / q11EdgeS005G017082F03LogDown)) + ((q11EdgeS005G017082F03LogK : Rat) * L2.hi))) = N3.frac (3145498045037) 1099511627776 := root129_rup_cert (3145498045037 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G017082F03LogPositive.lo = N3.frac (3145498045035) (1099511627776) := by simp only [q11EdgeS005G017082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G017082F03LogPositive.hi = N3.frac (3145498045037) (1099511627776) := by simp only [q11EdgeS005G017082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3145498045035 : Int) * 1099511627776 = (3145498045035 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogP6) / ((1 : Rat) - (q11EdgeS005G017082F03LogY ^ 2))))) + ((q11EdgeS005G017082F03LogK : Rat) * L2.lo))) = q11EdgeS005G017082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3145498045037 : Int) * 1099511627776 = (3145498045037 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F03LogY * q11EdgeS005G017082F03LogP6) / ((1 : Rat) - (q11EdgeS005G017082F03LogY ^ 2))))) + ((q11EdgeS005G017082F03LogUp - q11EdgeS005G017082F03LogDown) / q11EdgeS005G017082F03LogDown)) + ((q11EdgeS005G017082F03LogK : Rat) * L2.hi))) = q11EdgeS005G017082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G017082F03LogValue : QI := ⟨((3145498045035 : Rat) / 1099511627776), ((3145498045037 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G017082F03LogValue_exact : logI q11EdgeS005G017082F03LogArgument = q11EdgeS005G017082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082F03LogArgument q11EdgeS005G017082F03LogK q11EdgeS005G017082F03LogPositive q11EdgeS005G017082F03LogValue q11EdgeS005G017082F03LogK_exact q11EdgeS005G017082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F03LogArgument = N3.frac (360559295561576391443954494515177296439098761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20631986582389615662979396202888244025000000 < (360559295561576391443954494515177296439098761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082F03LogPositive.lo = N3.frac (3145498045035) (1099511627776) := by simp only [q11EdgeS005G017082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082F03LogPositive.hi = N3.frac (3145498045037) (1099511627776) := by simp only [q11EdgeS005G017082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082F03LogValue.lo = N3.frac (3145498045035) (1099511627776) := by simp only [q11EdgeS005G017082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082F03LogValue.hi = N3.frac (3145498045037) (1099511627776) := by simp only [q11EdgeS005G017082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3145498045035 : Int) * 1099511627776 = (3145498045035 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082F03LogPositive.lo = q11EdgeS005G017082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3145498045037 : Int) * 1099511627776 = (3145498045037 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082F03LogPositive.hi = q11EdgeS005G017082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082F03AtanMagnitude : Rat := ((18411361173532482293181 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082F03AtanReduced : Rat := ((4645543595675000000000 : Rat) / 18411361173532482293181)
def q11EdgeS005G017082F03AtanRatio : Rat := ((170813209167517706819 : Rat) / 78290988289804929172724)
def q11EdgeS005G017082F03AtanDown : Rat := ((2398885411 : Rat) / 1099511627776)
def q11EdgeS005G017082F03AtanUp : Rat := ((599721353 : Rat) / 274877906944)
def q11EdgeS005G017082F03AtanIndex : Nat := 1
theorem q11EdgeS005G017082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082F03AtanArgument = q11EdgeS005G017082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082F03AtanArgument = N3.frac (18411361173532482293181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4645543595675000000000 ≤ (18411361173532482293181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G017082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082F03AtanMagnitude = N3.frac (18411361173532482293181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18411361173532482293181 : Int) * 4645543595675000000000 = (18411361173532482293181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082F03AtanArgument = q11EdgeS005G017082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082F03AtanMagnitude = q11EdgeS005G017082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G017082F03AtanMagnitude = N3.frac (18411361173532482293181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4645543595675000000000 < (18411361173532482293181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G017082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (18411361173532482293181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18411361173532482293181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4645543595675000000000 * (18411361173532482293181 : Int) = (4645543595675000000000 : Int) * 1 * (18411361173532482293181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G017082F03AtanMagnitude) = N3.frac (4645543595675000000000) (18411361173532482293181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G017082F03AtanReduced = N3.frac (4645543595675000000000) (18411361173532482293181) := by simp only [q11EdgeS005G017082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (18411361173532482293181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (18411361173532482293181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4645543595675000000000 : Int) * 18411361173532482293181 = (4645543595675000000000 : Int) * 18411361173532482293181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G017082F03AtanMagnitude) = q11EdgeS005G017082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G017082F03AtanIndex_exact : atIdx q11EdgeS005G017082F03AtanReduced = q11EdgeS005G017082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G017082F03AtanReduced = N3.frac (4645543595675000000000) (18411361173532482293181) := by simp only [q11EdgeS005G017082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (18411361173532482293181 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 18411361173532482293181 ≤ (4645543595675000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (18411361173532482293181 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (4645543595675000000000 : Int) * 8 < (3 : Int) * 18411361173532482293181 := by decide +kernel
  have hBridge25 : q11EdgeS005G017082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G017082F03AtanIndex]
theorem q11EdgeS005G017082F03AtanRatio_exact : (q11EdgeS005G017082F03AtanReduced - (q11EdgeS005G017082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082F03AtanReduced * ((q11EdgeS005G017082F03AtanIndex : Rat) / 4)) = q11EdgeS005G017082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G017082F03AtanReduced = N3.frac (4645543595675000000000) (18411361173532482293181) := by simp only [q11EdgeS005G017082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G017082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G017082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G017082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (18411361173532482293181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73645444694129929172724 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4645543595675000000000 : Int) * 4 - (1 : Int) * 18411361173532482293181) * (73645444694129929172724 : Int) = (170813209167517706819 : Int) * 18411361173532482293181 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082F03AtanReduced - ((q11EdgeS005G017082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (170813209167517706819) (73645444694129929172724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (18411361173532482293181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18411361173532482293181 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4645543595675000000000 : Int) * (1 : Int) * (18411361173532482293181 : Int) = (1161385898918750000000 : Int) * 18411361173532482293181 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082F03AtanReduced * ((q11EdgeS005G017082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1161385898918750000000) (18411361173532482293181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18411361173532482293181 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18411361173532482293181 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 18411361173532482293181 + (1161385898918750000000 : Int) * 1) * (18411361173532482293181 : Int) = (19572747072451232293181 : Int) * 1 * 18411361173532482293181 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082F03AtanReduced * ((q11EdgeS005G017082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19572747072451232293181) (18411361173532482293181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (73645444694129929172724 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (18411361173532482293181 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (78290988289804929172724 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19572747072451232293181 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (170813209167517706819 : Int) * 18411361173532482293181 * (78290988289804929172724 : Int) = (170813209167517706819 : Int) * 73645444694129929172724 * (19572747072451232293181 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082F03AtanReduced - ((q11EdgeS005G017082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082F03AtanReduced * ((q11EdgeS005G017082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (170813209167517706819) (78290988289804929172724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082F03AtanRatio = N3.frac (170813209167517706819) (78290988289804929172724) := by simp only [q11EdgeS005G017082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (78290988289804929172724 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (78290988289804929172724 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (170813209167517706819 : Int) * 78290988289804929172724 = (170813209167517706819 : Int) * 78290988289804929172724 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082F03AtanReduced - ((q11EdgeS005G017082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082F03AtanReduced * ((q11EdgeS005G017082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082F03AtanDown_exact : rdn q11EdgeS005G017082F03AtanRatio = q11EdgeS005G017082F03AtanDown := by
  have hBridge1 : q11EdgeS005G017082F03AtanRatio = N3.frac (170813209167517706819) (78290988289804929172724) := by simp only [q11EdgeS005G017082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (78290988289804929172724 : Nat) := by decide +kernel
  have hInt3 : (2398885411 : Int) * 78290988289804929172724 ≤ (170813209167517706819 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (170813209167517706819 : Int) * 1099511627776 < ((2398885411 : Int)+1) * 78290988289804929172724 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082F03AtanRatio) = N3.frac (2398885411) 1099511627776 := root129_rdn_cert (2398885411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2398885411 : Int) * 1099511627776 = (2398885411 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082F03AtanRatio) = q11EdgeS005G017082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082F03AtanUp_exact : rup q11EdgeS005G017082F03AtanRatio = q11EdgeS005G017082F03AtanUp := by
  have hBridge1 : q11EdgeS005G017082F03AtanRatio = N3.frac (170813209167517706819) (78290988289804929172724) := by simp only [q11EdgeS005G017082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (78290988289804929172724 : Nat) := by decide +kernel
  have hInt3 : ((2398885412 : Int)-1) * 78290988289804929172724 < (170813209167517706819 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (170813209167517706819 : Int) * 1099511627776 ≤ (2398885412 : Int) * 78290988289804929172724 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082F03AtanRatio) = N3.frac (2398885412) 1099511627776 := root129_rup_cert (2398885412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082F03AtanUp = N3.frac (599721353) (274877906944) := by simp only [q11EdgeS005G017082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2398885412 : Int) * 274877906944 = (599721353 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082F03AtanRatio) = q11EdgeS005G017082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082F03AtanH0 : Rat := ((8947481630512933762162522365048602955048425610283941560966158419170429539566603870522678115786999804327663785438961821216973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G017082F03AtanH1 : Rat := ((2467057980373703103835060758102697982927563091563815167002145729884026313502565762223836567068480027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G017082F03AtanH2 : Rat := ((1224420852742907969448611269572180399704206279779038354443611886602480133693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G017082F03AtanH3 : Rat := ((144688126412970062312398869590123555367944296482415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G017082F03AtanH4 : Rat := ((13298132223899984944017647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G017082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082F03AtanP1 : Rat := ((5754651215108638921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G017082F03AtanP2 : Rat := ((33116010607551334422469680445156044241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G017082F03AtanP3 : Rat := ((190571090682295862469365401298146235094840955137970503961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G017082F03AtanP4 : Rat := ((1096670158559452501614324283160776061787964748997398307286129484295149266081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G017082F03AtanP5 : Rat := ((6310954260527537050868458531621294952577711596070322021980181573357195688099496400215981738601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G017082F03AtanP6 : Rat := ((36317340603839832892081756210165472366533277282516456605675776221631063005028136087532007404020905473252316689521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G017082F03AtanH6_exact : hsum (-q11EdgeS005G017082F03AtanDown ^ 2) 6 0 = q11EdgeS005G017082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge8 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (-5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082F03AtanH5_exact : hsum (-q11EdgeS005G017082F03AtanDown ^ 2) 5 1 = q11EdgeS005G017082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge8 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (-5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5754651215108638921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH6)) = q11EdgeS005G017082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F03AtanDown ^ 2) 5 0 q11EdgeS005G017082F03AtanH6 q11EdgeS005G017082F03AtanH5 q11EdgeS005G017082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bbbe0662256f2610 : q11EdgeS005G017082F03AtanH4 = N3.frac (13298132223899984944017647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanH4_exact : hsum (-q11EdgeS005G017082F03AtanDown ^ 2) 4 2 = q11EdgeS005G017082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge8 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (-5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F03AtanH4 = N3.frac (13298132223899984944017647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbbe0662256f2610
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5754651215108638921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5754651215108638921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH5) = N3.frac (-5754651215108638921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5754651215108638921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298132223899984944017647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH5)) = N3.frac (13298132223899984944017647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298132223899984944017647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298132223899984944017647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH5)) = q11EdgeS005G017082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F03AtanDown ^ 2) 4 1 q11EdgeS005G017082F03AtanH5 q11EdgeS005G017082F03AtanH4 q11EdgeS005G017082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fac87f07b6b2c61b : q11EdgeS005G017082F03AtanH3 = N3.frac (144688126412970062312398869590123555367944296482415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanH3_exact : hsum (-q11EdgeS005G017082F03AtanDown ^ 2) 3 3 = q11EdgeS005G017082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge8 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (-5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F03AtanH3 = N3.frac (144688126412970062312398869590123555367944296482415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fac87f07b6b2c61b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F03AtanH4 = N3.frac (13298132223899984944017647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbbe0662256f2610
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5754651215108638921 : Int) * (13298132223899984944017647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-76526112760941395132692684066225427575038887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH4) = N3.frac (-76526112760941395132692684066225427575038887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-76526112760941395132692684066225427575038887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688126412970062312398869590123555367944296482415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH4)) = N3.frac (144688126412970062312398869590123555367944296482415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688126412970062312398869590123555367944296482415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688126412970062312398869590123555367944296482415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH4)) = q11EdgeS005G017082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F03AtanDown ^ 2) 3 2 q11EdgeS005G017082F03AtanH4 q11EdgeS005G017082F03AtanH3 q11EdgeS005G017082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3f35631546d5091c : q11EdgeS005G017082F03AtanH2 = N3.frac (1224420852742907969448611269572180399704206279779038354443611886602480133693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanH2_exact : hsum (-q11EdgeS005G017082F03AtanDown ^ 2) 2 4 = q11EdgeS005G017082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge8 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (-5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F03AtanH2 = N3.frac (1224420852742907969448611269572180399704206279779038354443611886602480133693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f35631546d5091c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F03AtanH3 = N3.frac (144688126412970062312398869590123555367944296482415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fac87f07b6b2c61b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5754651215108638921 : Int) * (144688126412970062312398869590123555367944296482415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-832629702474190522779688532426352848012151153116706932242178661074215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH3) = N3.frac (-832629702474190522779688532426352848012151153116706932242178661074215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-832629702474190522779688532426352848012151153116706932242178661074215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224420852742907969448611269572180399704206279779038354443611886602480133693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH3)) = N3.frac (1224420852742907969448611269572180399704206279779038354443611886602480133693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224420852742907969448611269572180399704206279779038354443611886602480133693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224420852742907969448611269572180399704206279779038354443611886602480133693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH3)) = q11EdgeS005G017082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F03AtanDown ^ 2) 2 3 q11EdgeS005G017082F03AtanH3 q11EdgeS005G017082F03AtanH2 q11EdgeS005G017082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bde4d303ca1e23b8 : q11EdgeS005G017082F03AtanH1 = N3.frac (2467057980373703103835060758102697982927563091563815167002145729884026313502565762223836567068480027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanH1_exact : hsum (-q11EdgeS005G017082F03AtanDown ^ 2) 1 5 = q11EdgeS005G017082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge8 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (-5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F03AtanH1 = N3.frac (2467057980373703103835060758102697982927563091563815167002145729884026313502565762223836567068480027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bde4d303ca1e23b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F03AtanH2 = N3.frac (1224420852742907969448611269572180399704206279779038354443611886602480133693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f35631546d5091c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5754651215108638921 : Int) * (1224420852742907969448611269572180399704206279779038354443611886602480133693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7046114948041331189312523134709438560631758118782286687327150637469774074073052684643343265253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH2) = N3.frac (-7046114948041331189312523134709438560631758118782286687327150637469774074073052684643343265253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7046114948041331189312523134709438560631758118782286687327150637469774074073052684643343265253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467057980373703103835060758102697982927563091563815167002145729884026313502565762223836567068480027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH2)) = N3.frac (2467057980373703103835060758102697982927563091563815167002145729884026313502565762223836567068480027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467057980373703103835060758102697982927563091563815167002145729884026313502565762223836567068480027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467057980373703103835060758102697982927563091563815167002145729884026313502565762223836567068480027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH2)) = q11EdgeS005G017082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F03AtanDown ^ 2) 1 4 q11EdgeS005G017082F03AtanH2 q11EdgeS005G017082F03AtanH1 q11EdgeS005G017082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b5311750cd5c53ff : q11EdgeS005G017082F03AtanH0 = N3.frac (8947481630512933762162522365048602955048425610283941560966158419170429539566603870522678115786999804327663785438961821216973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanH0_exact : hsum (-q11EdgeS005G017082F03AtanDown ^ 2) 0 6 = q11EdgeS005G017082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge8 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (-5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F03AtanH0 = N3.frac (8947481630512933762162522365048602955048425610283941560966158419170429539566603870522678115786999804327663785438961821216973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5311750cd5c53ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F03AtanH1 = N3.frac (2467057980373703103835060758102697982927563091563815167002145729884026313502565762223836567068480027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bde4d303ca1e23b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5754651215108638921 : Int) * (2467057980373703103835060758102697982927563091563815167002145729884026313502565762223836567068480027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14197058204500995237565941833189504004961869317910992076251242914470721750868869043033328677781597740705446608243330867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH1) = N3.frac (-14197058204500995237565941833189504004961869317910992076251242914470721750868869043033328677781597740705446608243330867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14197058204500995237565941833189504004961869317910992076251242914470721750868869043033328677781597740705446608243330867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947481630512933762162522365048602955048425610283941560966158419170429539566603870522678115786999804327663785438961821216973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH1)) = N3.frac (8947481630512933762162522365048602955048425610283941560966158419170429539566603870522678115786999804327663785438961821216973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947481630512933762162522365048602955048425610283941560966158419170429539566603870522678115786999804327663785438961821216973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947481630512933762162522365048602955048425610283941560966158419170429539566603870522678115786999804327663785438961821216973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082F03AtanDown ^ 2)) * q11EdgeS005G017082F03AtanH1)) = q11EdgeS005G017082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F03AtanDown ^ 2) 0 5 q11EdgeS005G017082F03AtanH1 q11EdgeS005G017082F03AtanH0 q11EdgeS005G017082F03AtanH1_exact hBridge33
theorem q11EdgeS005G017082F03AtanP0_exact : (q11EdgeS005G017082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G017082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_22c48399cda6166d : q11EdgeS005G017082F03AtanP1 = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanP1_exact : (q11EdgeS005G017082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G017082F03AtanP1 = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22c48399cda6166d
  have hBridge2 : q11EdgeS005G017082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge10 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5754651215108638921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F03AtanP0 * (q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5754651215108638921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5754651215108638921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F03AtanP0 * (q11EdgeS005G017082F03AtanDown ^ 2)) = q11EdgeS005G017082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F03AtanDown ^ 2) 0 q11EdgeS005G017082F03AtanP0 q11EdgeS005G017082F03AtanP1 q11EdgeS005G017082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_129db00e9a22e700 : q11EdgeS005G017082F03AtanP2 = N3.frac (33116010607551334422469680445156044241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanP2_exact : (q11EdgeS005G017082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G017082F03AtanP2 = N3.frac (33116010607551334422469680445156044241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_129db00e9a22e700
  have hBridge2 : q11EdgeS005G017082F03AtanP1 = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22c48399cda6166d
  have hBridge3 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge10 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5754651215108638921 : Int) * (5754651215108638921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33116010607551334422469680445156044241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F03AtanP1 * (q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (33116010607551334422469680445156044241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33116010607551334422469680445156044241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33116010607551334422469680445156044241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F03AtanP1 * (q11EdgeS005G017082F03AtanDown ^ 2)) = q11EdgeS005G017082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F03AtanDown ^ 2) 1 q11EdgeS005G017082F03AtanP1 q11EdgeS005G017082F03AtanP2 q11EdgeS005G017082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f261353f8e2e572 : q11EdgeS005G017082F03AtanP3 = N3.frac (190571090682295862469365401298146235094840955137970503961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanP3_exact : (q11EdgeS005G017082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G017082F03AtanP3 = N3.frac (190571090682295862469365401298146235094840955137970503961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f261353f8e2e572
  have hBridge2 : q11EdgeS005G017082F03AtanP2 = N3.frac (33116010607551334422469680445156044241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_129db00e9a22e700
  have hBridge3 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge10 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33116010607551334422469680445156044241 : Int) * (5754651215108638921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (190571090682295862469365401298146235094840955137970503961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F03AtanP2 * (q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (190571090682295862469365401298146235094840955137970503961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (190571090682295862469365401298146235094840955137970503961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (190571090682295862469365401298146235094840955137970503961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F03AtanP2 * (q11EdgeS005G017082F03AtanDown ^ 2)) = q11EdgeS005G017082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F03AtanDown ^ 2) 2 q11EdgeS005G017082F03AtanP2 q11EdgeS005G017082F03AtanP3 q11EdgeS005G017082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_628cec5d664c10eb : q11EdgeS005G017082F03AtanP4 = N3.frac (1096670158559452501614324283160776061787964748997398307286129484295149266081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanP4_exact : (q11EdgeS005G017082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G017082F03AtanP4 = N3.frac (1096670158559452501614324283160776061787964748997398307286129484295149266081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_628cec5d664c10eb
  have hBridge2 : q11EdgeS005G017082F03AtanP3 = N3.frac (190571090682295862469365401298146235094840955137970503961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f261353f8e2e572
  have hBridge3 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge10 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (190571090682295862469365401298146235094840955137970503961 : Int) * (5754651215108638921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1096670158559452501614324283160776061787964748997398307286129484295149266081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F03AtanP3 * (q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (1096670158559452501614324283160776061787964748997398307286129484295149266081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1096670158559452501614324283160776061787964748997398307286129484295149266081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1096670158559452501614324283160776061787964748997398307286129484295149266081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F03AtanP3 * (q11EdgeS005G017082F03AtanDown ^ 2)) = q11EdgeS005G017082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F03AtanDown ^ 2) 3 q11EdgeS005G017082F03AtanP3 q11EdgeS005G017082F03AtanP4 q11EdgeS005G017082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c08ceccbe124b5d : q11EdgeS005G017082F03AtanP5 = N3.frac (6310954260527537050868458531621294952577711596070322021980181573357195688099496400215981738601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanP5_exact : (q11EdgeS005G017082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G017082F03AtanP5 = N3.frac (6310954260527537050868458531621294952577711596070322021980181573357195688099496400215981738601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c08ceccbe124b5d
  have hBridge2 : q11EdgeS005G017082F03AtanP4 = N3.frac (1096670158559452501614324283160776061787964748997398307286129484295149266081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_628cec5d664c10eb
  have hBridge3 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge10 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1096670158559452501614324283160776061787964748997398307286129484295149266081 : Int) * (5754651215108638921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6310954260527537050868458531621294952577711596070322021980181573357195688099496400215981738601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F03AtanP4 * (q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (6310954260527537050868458531621294952577711596070322021980181573357195688099496400215981738601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6310954260527537050868458531621294952577711596070322021980181573357195688099496400215981738601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6310954260527537050868458531621294952577711596070322021980181573357195688099496400215981738601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F03AtanP4 * (q11EdgeS005G017082F03AtanDown ^ 2)) = q11EdgeS005G017082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F03AtanDown ^ 2) 4 q11EdgeS005G017082F03AtanP4 q11EdgeS005G017082F03AtanP5 q11EdgeS005G017082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3a648954dc706949 : q11EdgeS005G017082F03AtanP6 = N3.frac (36317340603839832892081756210165472366533277282516456605675776221631063005028136087532007404020905473252316689521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanP6_exact : (q11EdgeS005G017082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G017082F03AtanP6 = N3.frac (36317340603839832892081756210165472366533277282516456605675776221631063005028136087532007404020905473252316689521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3a648954dc706949
  have hBridge2 : q11EdgeS005G017082F03AtanP5 = N3.frac (6310954260527537050868458531621294952577711596070322021980181573357195688099496400215981738601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c08ceccbe124b5d
  have hBridge3 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2398885411 : Int) * (2398885411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5754651215108638921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F03AtanDown ^ 2) = (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanDown) := pow_two q11EdgeS005G017082F03AtanDown
  have hBridge10 : (q11EdgeS005G017082F03AtanDown ^ 2) = N3.frac (5754651215108638921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6310954260527537050868458531621294952577711596070322021980181573357195688099496400215981738601 : Int) * (5754651215108638921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (36317340603839832892081756210165472366533277282516456605675776221631063005028136087532007404020905473252316689521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F03AtanP5 * (q11EdgeS005G017082F03AtanDown ^ 2)) = N3.frac (36317340603839832892081756210165472366533277282516456605675776221631063005028136087532007404020905473252316689521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36317340603839832892081756210165472366533277282516456605675776221631063005028136087532007404020905473252316689521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (36317340603839832892081756210165472366533277282516456605675776221631063005028136087532007404020905473252316689521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F03AtanP5 * (q11EdgeS005G017082F03AtanDown ^ 2)) = q11EdgeS005G017082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F03AtanDown ^ 2) 5 q11EdgeS005G017082F03AtanP5 q11EdgeS005G017082F03AtanP6 q11EdgeS005G017082F03AtanP5_exact hBridge19
def q11EdgeS005G017082F03AtanSeries : QI := ⟨((25948363420149656699034599600845078469219792076708319792391844223136176190287354632959428802836670267373407168655514540786471969254728153155119231826012670473 : Rat) / (3465 * 2 ^ 520)), ((25948363430966515425879512682582359312721581651072484592536459671977676830946343630425309990205966530504983278250473547802168252560443854236181841577100703223 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G017082F03AtanShifted : QI := ⟨((280336740037157214801546501421609269124382761802986564726054773606222276233860653501266436604109406186276820712168770613813309049480477981062286399762345476706789029225132473 : Rat) / (330448150634765625 * 2 ^ 520)), ((280336740038188790839013641330789895374260126518866118740068370023061690247171162695024808750510065221362140733272333830977542066665421835792862943395816603602747835075038791 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G017082F03AtanPositive : QI := ⟨((1501307335228003280697368560812702293620311628398974385712837962797908860074728964428714110303327423354536076651177904200578551430237047041676657978036102176665322913551577529 : Rat) / (330448150634765625 * 2 ^ 520)), ((1501307335229034856740506849950062985659986844264607755258066891559517883835819275917699034251999181055956662107236096370006695627672988719430703418635319747026173393450077767 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G017082F03AtanValue : QI := ⟨((363838263977 : Rat) / 274877906944), ((727676527955 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fbcfd52cab79d790 : q11EdgeS005G017082F03AtanSeries.lo = N3.frac (25948363420149656699034599600845078469219792076708319792391844223136176190287354632959428802836670267373407168655514540786471969254728153155119231826012670473) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ffb8fcfee059729 : q11EdgeS005G017082F03AtanSeries.hi = N3.frac (25948363430966515425879512682582359312721581651072484592536459671977676830946343630425309990205966530504983278250473547802168252560443854236181841577100703223) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanSeries_exact : atser q11EdgeS005G017082F03AtanRatio = q11EdgeS005G017082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082F03AtanRatio q11EdgeS005G017082F03AtanDown q11EdgeS005G017082F03AtanUp q11EdgeS005G017082F03AtanH0 q11EdgeS005G017082F03AtanP6 q11EdgeS005G017082F03AtanSeries
    q11EdgeS005G017082F03AtanDown_exact q11EdgeS005G017082F03AtanUp_exact q11EdgeS005G017082F03AtanH0_exact q11EdgeS005G017082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F03AtanDown = N3.frac (2398885411) (1099511627776) := by simp only [q11EdgeS005G017082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082F03AtanUp = N3.frac (599721353) (274877906944) := by simp only [q11EdgeS005G017082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082F03AtanH0 = N3.frac (8947481630512933762162522365048602955048425610283941560966158419170429539566603870522678115786999804327663785438961821216973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5311750cd5c53ff
  have hBridge7 : q11EdgeS005G017082F03AtanP6 = N3.frac (36317340603839832892081756210165472366533277282516456605675776221631063005028136087532007404020905473252316689521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3a648954dc706949
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2398885411 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G017082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2398885411 : Int) * (8947481630512933762162522365048602955048425610283941560966158419170429539566603870522678115786999804327663785438961821216973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (21463983148627969248861018712476309934797156995028918978178284496462766145069773287812985476610402614061487318602559743903386795280903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanH0) = N3.frac (21463983148627969248861018712476309934797156995028918978178284496462766145069773287812985476610402614061487318602559743903386795280903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2398885411 : Int) * (36317340603839832892081756210165472366533277282516456605675776221631063005028136087532007404020905473252316689521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (87121138540869305705492862391824601556000323519046453118770199374171459667183815304903151557049732878795033228443743478131 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanP6) = N3.frac (87121138540869305705492862391824601556000323519046453118770199374171459667183815304903151557049732878795033228443743478131) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (87121138540869305705492862391824601556000323519046453118770199374171459667183815304903151557049732878795033228443743478131 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6701626041605331208114835568601892427384640270695881009136169182628573820552601177300242427465364067599617940649518729087 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanP6) / (13 : Rat)) = N3.frac (6701626041605331208114835568601892427384640270695881009136169182628573820552601177300242427465364067599617940649518729087) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((21463983148627969248861018712476309934797156995028918978178284496462766145069773287812985476610402614061487318602559743903386795280903 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (6701626041605331208114835568601892427384640270695881009136169182628573820552601177300242427465364067599617940649518729087 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (25948363420149656699034599600845078469219792076708319792391844223136176190287354632959428802836670267373407168655514540786471969254728153155119231826012670473 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanH0) - ((q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanP6) / (13 : Rat))) = N3.frac (25948363420149656699034599600845078469219792076708319792391844223136176190287354632959428802836670267373407168655514540786471969254728153155119231826012670473) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((21463983148627969248861018712476309934797156995028918978178284496462766145069773287812985476610402614061487318602559743903386795280903 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (6701626041605331208114835568601892427384640270695881009136169182628573820552601177300242427465364067599617940649518729087 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (25948363420149656699034599600845124911488260401653592028202334634250697965844430555414822116489105883389983598181673231466494304227716618507447932990805243383 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanH0) + ((q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanP6) / (13 : Rat))) = N3.frac (25948363420149656699034599600845124911488260401653592028202334634250697965844430555414822116489105883389983598181673231466494304227716618507447932990805243383) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((599721353 : Int) * 1099511627776 - (2398885411 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G017082F03AtanUp - q11EdgeS005G017082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((25948363420149656699034599600845124911488260401653592028202334634250697965844430555414822116489105883389983598181673231466494304227716618507447932990805243383 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (25948363430966515425879512682582359312721581651072484592536459671977676830946343630425309990205966530504983278250473547802168252560443854236181841577100703223 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanH0) + ((q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G017082F03AtanUp - q11EdgeS005G017082F03AtanDown)) = N3.frac (25948363430966515425879512682582359312721581651072484592536459671977676830946343630425309990205966530504983278250473547802168252560443854236181841577100703223) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G017082F03AtanSeries.lo = N3.frac (25948363420149656699034599600845078469219792076708319792391844223136176190287354632959428802836670267373407168655514540786471969254728153155119231826012670473) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbcfd52cab79d790
  have hBridge52 : q11EdgeS005G017082F03AtanSeries.hi = N3.frac (25948363430966515425879512682582359312721581651072484592536459671977676830946343630425309990205966530504983278250473547802168252560443854236181841577100703223) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ffb8fcfee059729
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (25948363420149656699034599600845078469219792076708319792391844223136176190287354632959428802836670267373407168655514540786471969254728153155119231826012670473 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (25948363420149656699034599600845078469219792076708319792391844223136176190287354632959428802836670267373407168655514540786471969254728153155119231826012670473 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanH0) - ((q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanP6) / (13 : Rat))) = q11EdgeS005G017082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (25948363430966515425879512682582359312721581651072484592536459671977676830946343630425309990205966530504983278250473547802168252560443854236181841577100703223 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (25948363430966515425879512682582359312721581651072484592536459671977676830946343630425309990205966530504983278250473547802168252560443854236181841577100703223 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanH0) + ((q11EdgeS005G017082F03AtanDown * q11EdgeS005G017082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G017082F03AtanUp - q11EdgeS005G017082F03AtanDown)) = q11EdgeS005G017082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_07d860e7ca9b8ee3 : q11EdgeS005G017082F03AtanShifted.lo = N3.frac (280336740037157214801546501421609269124382761802986564726054773606222276233860653501266436604109406186276820712168770613813309049480477981062286399762345476706789029225132473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d697407ff715f056 : q11EdgeS005G017082F03AtanShifted.hi = N3.frac (280336740038188790839013641330789895374260126518866118740068370023061690247171162695024808750510065221362140733272333830977542066665421835792862943395816603602747835075038791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanShifted_exact : atanS q11EdgeS005G017082F03AtanReduced = q11EdgeS005G017082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082F03AtanReduced q11EdgeS005G017082F03AtanRatio q11EdgeS005G017082F03AtanIndex q11EdgeS005G017082F03AtanSeries q11EdgeS005G017082F03AtanShifted
    q11EdgeS005G017082F03AtanIndex_exact q11EdgeS005G017082F03AtanRatio_exact q11EdgeS005G017082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082F03AtanSeries.lo = N3.frac (25948363420149656699034599600845078469219792076708319792391844223136176190287354632959428802836670267373407168655514540786471969254728153155119231826012670473) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbcfd52cab79d790
  have hBridge9 : q11EdgeS005G017082F03AtanSeries.hi = N3.frac (25948363430966515425879512682582359312721581651072484592536459671977676830946343630425309990205966530504983278250473547802168252560443854236181841577100703223) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ffb8fcfee059729
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (25948363420149656699034599600845078469219792076708319792391844223136176190287354632959428802836670267373407168655514540786471969254728153155119231826012670473 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (280336740037157214801546501421609269124382761802986564726054773606222276233860653501266436604109406186276820712168770613813309049480477981062286399762345476706789029225132473 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G017082F03AtanSeries.lo) = N3.frac (280336740037157214801546501421609269124382761802986564726054773606222276233860653501266436604109406186276820712168770613813309049480477981062286399762345476706789029225132473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (25948363430966515425879512682582359312721581651072484592536459671977676830946343630425309990205966530504983278250473547802168252560443854236181841577100703223 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (280336740038188790839013641330789895374260126518866118740068370023061690247171162695024808750510065221362140733272333830977542066665421835792862943395816603602747835075038791 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G017082F03AtanSeries.hi) = N3.frac (280336740038188790839013641330789895374260126518866118740068370023061690247171162695024808750510065221362140733272333830977542066665421835792862943395816603602747835075038791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082F03AtanShifted.lo = N3.frac (280336740037157214801546501421609269124382761802986564726054773606222276233860653501266436604109406186276820712168770613813309049480477981062286399762345476706789029225132473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07d860e7ca9b8ee3
  have hBridge21 : q11EdgeS005G017082F03AtanShifted.hi = N3.frac (280336740038188790839013641330789895374260126518866118740068370023061690247171162695024808750510065221362140733272333830977542066665421835792862943395816603602747835075038791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d697407ff715f056
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (280336740037157214801546501421609269124382761802986564726054773606222276233860653501266436604109406186276820712168770613813309049480477981062286399762345476706789029225132473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (280336740037157214801546501421609269124382761802986564726054773606222276233860653501266436604109406186276820712168770613813309049480477981062286399762345476706789029225132473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G017082F03AtanSeries.lo) = q11EdgeS005G017082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (280336740038188790839013641330789895374260126518866118740068370023061690247171162695024808750510065221362140733272333830977542066665421835792862943395816603602747835075038791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (280336740038188790839013641330789895374260126518866118740068370023061690247171162695024808750510065221362140733272333830977542066665421835792862943395816603602747835075038791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G017082F03AtanSeries.hi) = q11EdgeS005G017082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c08c606939e59931 : q11EdgeS005G017082F03AtanPositive.lo = N3.frac (1501307335228003280697368560812702293620311628398974385712837962797908860074728964428714110303327423354536076651177904200578551430237047041676657978036102176665322913551577529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b46124cf8dae9158 : q11EdgeS005G017082F03AtanPositive.hi = N3.frac (1501307335229034856740506849950062985659986844264607755258066891559517883835819275917699034251999181055956662107236096370006695627672988719430703418635319747026173393450077767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F03AtanPositive_exact : atanP q11EdgeS005G017082F03AtanMagnitude = q11EdgeS005G017082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082F03AtanMagnitude q11EdgeS005G017082F03AtanReduced q11EdgeS005G017082F03AtanShifted q11EdgeS005G017082F03AtanPositive
    q11EdgeS005G017082F03AtanReduced_exact q11EdgeS005G017082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F03AtanMagnitude = N3.frac (18411361173532482293181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4645543595675000000000 < (18411361173532482293181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G017082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G017082F03AtanShifted.lo = N3.frac (280336740037157214801546501421609269124382761802986564726054773606222276233860653501266436604109406186276820712168770613813309049480477981062286399762345476706789029225132473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07d860e7ca9b8ee3
  have hBridge24 : q11EdgeS005G017082F03AtanShifted.hi = N3.frac (280336740038188790839013641330789895374260126518866118740068370023061690247171162695024808750510065221362140733272333830977542066665421835792862943395816603602747835075038791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d697407ff715f056
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (280336740038188790839013641330789895374260126518866118740068370023061690247171162695024808750510065221362140733272333830977542066665421835792862943395816603602747835075038791 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1501307335228003280697368560812702293620311628398974385712837962797908860074728964428714110303327423354536076651177904200578551430237047041676657978036102176665322913551577529 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082F03AtanShifted.hi) = N3.frac (1501307335228003280697368560812702293620311628398974385712837962797908860074728964428714110303327423354536076651177904200578551430237047041676657978036102176665322913551577529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (280336740037157214801546501421609269124382761802986564726054773606222276233860653501266436604109406186276820712168770613813309049480477981062286399762345476706789029225132473 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1501307335229034856740506849950062985659986844264607755258066891559517883835819275917699034251999181055956662107236096370006695627672988719430703418635319747026173393450077767 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082F03AtanShifted.lo) = N3.frac (1501307335229034856740506849950062985659986844264607755258066891559517883835819275917699034251999181055956662107236096370006695627672988719430703418635319747026173393450077767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G017082F03AtanPositive.lo = N3.frac (1501307335228003280697368560812702293620311628398974385712837962797908860074728964428714110303327423354536076651177904200578551430237047041676657978036102176665322913551577529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c08c606939e59931
  have hBridge46 : q11EdgeS005G017082F03AtanPositive.hi = N3.frac (1501307335229034856740506849950062985659986844264607755258066891559517883835819275917699034251999181055956662107236096370006695627672988719430703418635319747026173393450077767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b46124cf8dae9158
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1501307335228003280697368560812702293620311628398974385712837962797908860074728964428714110303327423354536076651177904200578551430237047041676657978036102176665322913551577529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1501307335228003280697368560812702293620311628398974385712837962797908860074728964428714110303327423354536076651177904200578551430237047041676657978036102176665322913551577529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082F03AtanShifted.hi) = q11EdgeS005G017082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1501307335229034856740506849950062985659986844264607755258066891559517883835819275917699034251999181055956662107236096370006695627672988719430703418635319747026173393450077767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1501307335229034856740506849950062985659986844264607755258066891559517883835819275917699034251999181055956662107236096370006695627672988719430703418635319747026173393450077767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082F03AtanShifted.lo) = q11EdgeS005G017082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G017082F03AtanValue_exact : atanI q11EdgeS005G017082F03AtanArgument = q11EdgeS005G017082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082F03AtanArgument q11EdgeS005G017082F03AtanMagnitude q11EdgeS005G017082F03AtanPositive q11EdgeS005G017082F03AtanValue
    q11EdgeS005G017082F03AtanMagnitude_exact q11EdgeS005G017082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F03AtanArgument = N3.frac (18411361173532482293181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4645543595675000000000 ≤ (18411361173532482293181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G017082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082F03AtanPositive.lo = N3.frac (1501307335228003280697368560812702293620311628398974385712837962797908860074728964428714110303327423354536076651177904200578551430237047041676657978036102176665322913551577529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c08c606939e59931
  have hBridge10 : q11EdgeS005G017082F03AtanPositive.hi = N3.frac (1501307335229034856740506849950062985659986844264607755258066891559517883835819275917699034251999181055956662107236096370006695627672988719430703418635319747026173393450077767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b46124cf8dae9158
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1455353055908 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1501307335228003280697368560812702293620311628398974385712837962797908860074728964428714110303327423354536076651177904200578551430237047041676657978036102176665322913551577529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 159927963673898665795389268328280008480238276068068848849588746316176937107894528242338960138761775537984354650147243634253438950856778332687567449770048251765938243453845504 rfl
  have hInt13 : (1501307335228003280697368560812702293620311628398974385712837962797908860074728964428714110303327423354536076651177904200578551430237047041676657978036102176665322913551577529 : Int) * 1099511627776 < ((1455353055908 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 974301881962114492164180961622483097762828192885853100706371712729133423346325205024714126852164014914797881400052320970440340442292510360290767359948735748234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS005G017082F03AtanPositive.lo) = N3.frac (1455353055908) 1099511627776 := root129_rdn_cert (1455353055908 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1455353055910 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1501307335229034856740506849950062985659986844264607755258066891559517883835819275917699034251999181055956662107236096370006695627672988719430703418635319747026173393450077767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 159927972403590992727012399358659073023898853012551216535109859717536694450362819702935656555848087470656311387703288619201019152458439802026060259489787108716702187957256191 rfl
  have hInt17 : (1501307335229034856740506849950062985659986844264607755258066891559517883835819275917699034251999181055956662107236096370006695627672988719430703418635319747026173393450077767 : Int) * 1099511627776 ≤ (1455353055910 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 974301873232422165232557830592104033219167615941370733020850599327773666003856913564117430435077702982125924662496275985492760240690848890952274550228996891283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS005G017082F03AtanPositive.hi) = N3.frac (1455353055910) 1099511627776 := root129_rup_cert (1455353055910 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G017082F03AtanValue.lo = N3.frac (363838263977) (274877906944) := by simp only [q11EdgeS005G017082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G017082F03AtanValue.hi = N3.frac (727676527955) (549755813888) := by simp only [q11EdgeS005G017082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1455353055908 : Int) * 274877906944 = (363838263977 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G017082F03AtanPositive.lo) = q11EdgeS005G017082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1455353055910 : Int) * 549755813888 = (727676527955 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G017082F03AtanPositive.hi) = q11EdgeS005G017082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G017082F03 : EV := ⟨⟨((3406652835839 : Rat) / 1099511627776), ((3406652835847 : Rat) / 1099511627776)⟩, ⟨((3145498045035 : Rat) / 2199023255552), ((3145498045037 : Rat) / 2199023255552)⟩, ⟨((363838263977 : Rat) / 274877906944), ((727676527955 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G017082F03AtU_exact : edge q11EdgeS005G017082F03U q11EdgeS005G017082Y = q11EdgeS005G017082F03 := by
  refine q11Edge082_exact q11EdgeS005G017082F03U q11EdgeS005G017082Y q11EdgeS005G017082F03LogArgument q11EdgeS005G017082F03AtanArgument q11EdgeS005G017082F03LogValue q11EdgeS005G017082F03AtanValue q11EdgeS005G017082F03
    q11EdgeS005G017082F03LogArgument_exact q11EdgeS005G017082F03AtanArgument_exact q11EdgeS005G017082F03LogValue_exact q11EdgeS005G017082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F03U = N3.frac (18411361173532482293181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 4542244663422437845000 ≤ (18411361173532482293181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G017082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082F03LogValue.lo = N3.frac (3145498045035) (1099511627776) := by simp only [q11EdgeS005G017082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082F03LogValue.hi = N3.frac (3145498045037) (1099511627776) := by simp only [q11EdgeS005G017082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3145498045035 : Int) * (2199023255552 : Int) = (3145498045035 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.lo) = N3.frac (3145498045035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3145498045037 : Int) * (2199023255552 : Int) = (3145498045037 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.hi) = N3.frac (3145498045037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082F03AtanValue.lo = N3.frac (363838263977) (274877906944) := by simp only [q11EdgeS005G017082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082F03AtanValue.hi = N3.frac (727676527955) (549755813888) := by simp only [q11EdgeS005G017082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3145498045035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (946474789483 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.lo) - (1 : Rat)) = N3.frac (946474789483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (18411361173532482293181 : Int) * (946474789483 : Int) * (9988501647272907764156271165440000 : Int) = (17425889190814636009900912061415423 : Int) * 4542244663422437845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.lo) - (1 : Rat))) = N3.frac (17425889190814636009900912061415423) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (363838263977 : Int) * (3901758455965979595373543424 : Int) = (5281957865874570017185859375 : Int) * 908448932684487569 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082F03AtanValue.lo) = N3.frac (5281957865874570017185859375) (3901758455965979595373543424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((17425889190814636009900912061415423 : Int) * 3901758455965979595373543424 + (5281957865874570017185859375 : Int) * 9988501647272907764156271165440000) * (9988501647272907764156271165440000 : Int) = (30947701327453535253896712061415423 : Int) * 9988501647272907764156271165440000 * 3901758455965979595373543424 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F03AtanValue.lo)) = N3.frac (30947701327453535253896712061415423) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3145498045037 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (946474789485 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.hi) - (1 : Rat)) = N3.frac (946474789485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1997700329454581552831254233088000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (18411361173532482293181 : Int) * (946474789485 : Int) * (1997700329454581552831254233088000 : Int) = (3485177838170291746449595405200357 : Int) * 4542244663422437845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.hi) - (1 : Rat))) = N3.frac (3485177838170291746449595405200357) (1997700329454581552831254233088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (727676527955 : Int) * (7803516911931959190747086848 : Int) = (10563915731763657358108203125 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082F03AtanValue.hi) = N3.frac (10563915731763657358108203125) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1997700329454581552831254233088000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1997700329454581552831254233088000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3485177838170291746449595405200357 : Int) * 7803516911931959190747086848 + (10563915731763657358108203125 : Int) * 1997700329454581552831254233088000) * (1997700329454581552831254233088000 : Int) = (6189540265501788030125295405200357 : Int) * 1997700329454581552831254233088000 * 7803516911931959190747086848 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F03AtanValue.hi)) = N3.frac (6189540265501788030125295405200357) (1997700329454581552831254233088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9988501647272907764156271165440000 : Nat) := by decide +kernel
  have hInt79 : (3406652835839 : Int) * 9988501647272907764156271165440000 ≤ (30947701327453535253896712061415423 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (30947701327453535253896712061415423 : Int) * 1099511627776 < ((3406652835839 : Int)+1) * 9988501647272907764156271165440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F03AtanValue.lo))) = N3.frac (3406652835839) 1099511627776 := root129_rdn_cert (3406652835839 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1997700329454581552831254233088000 : Nat) := by decide +kernel
  have hInt83 : ((3406652835847 : Int)-1) * 1997700329454581552831254233088000 < (6189540265501788030125295405200357 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (6189540265501788030125295405200357 : Int) * 1099511627776 ≤ (3406652835847 : Int) * 1997700329454581552831254233088000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F03AtanValue.hi))) = N3.frac (3406652835847) 1099511627776 := root129_rup_cert (3406652835847 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082F03.g.lo = N3.frac (3406652835839) (1099511627776) := by simp only [q11EdgeS005G017082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3406652835839 : Int) * 1099511627776 = (3406652835839 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F03AtanValue.lo))) = q11EdgeS005G017082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082F03.g.hi = N3.frac (3406652835847) (1099511627776) := by simp only [q11EdgeS005G017082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3406652835847 : Int) * 1099511627776 = (3406652835847 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F03AtanValue.hi))) = q11EdgeS005G017082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082F03.l.lo = N3.frac (3145498045035) (2199023255552) := by simp only [q11EdgeS005G017082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3145498045035 : Int) * 2199023255552 = (3145498045035 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.lo) = q11EdgeS005G017082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082F03.l.hi = N3.frac (3145498045037) (2199023255552) := by simp only [q11EdgeS005G017082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3145498045037 : Int) * 2199023255552 = (3145498045037 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F03LogValue.hi) = q11EdgeS005G017082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082F03.a.lo = N3.frac (363838263977) (274877906944) := by simp only [q11EdgeS005G017082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (363838263977 : Int) * 274877906944 = (363838263977 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082F03AtanValue.lo = q11EdgeS005G017082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082F03.a.hi = N3.frac (727676527955) (549755813888) := by simp only [q11EdgeS005G017082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (727676527955 : Int) * 549755813888 = (727676527955 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082F03AtanValue.hi = q11EdgeS005G017082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082F03_exact : edge (q11EdgeS005G017082X + frequencyEdge 3) q11EdgeS005G017082Y = q11EdgeS005G017082F03 := by
  rw [q11EdgeS005G017082F03U_exact]
  exact q11EdgeS005G017082F03AtU_exact

end Li2Lean.P0.Q11Data
end
