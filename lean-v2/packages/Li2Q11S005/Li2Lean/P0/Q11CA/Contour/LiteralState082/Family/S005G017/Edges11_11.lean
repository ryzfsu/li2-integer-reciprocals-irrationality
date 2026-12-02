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

def q11EdgeS005G017082F02U : Rat := ((13869116510110044448181 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082F02LogArgument : Rat := ((213933468070324026524919627917195460794208761 : Rat) / 20631986582389615662979396202888244025000000)
def q11EdgeS005G017082F02AtanArgument : Rat := ((13869116510110044448181 : Rat) / 4645543595675000000000)
theorem q11EdgeS005G017082F02U_exact : q11EdgeS005G017082X + frequencyEdge 2 = q11EdgeS005G017082F02U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 2 + (5 : Int) * 4542244663422437845000) * (4542244663422437845000 : Int) = (13869116510110044448181 : Int) * 4542244663422437845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X + frequencyEdge 2) = N3.frac (13869116510110044448181) (4542244663422437845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082F02U = N3.frac (13869116510110044448181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13869116510110044448181 : Int) * 4542244663422437845000 = (13869116510110044448181 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X + frequencyEdge 2) = q11EdgeS005G017082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082F02LogArgument_exact : q11EdgeS005G017082F02U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082F02LogArgument := by
  have hBridge1 : q11EdgeS005G017082F02U = N3.frac (13869116510110044448181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13869116510110044448181 : Int) * (13869116510110044448181 : Int) * (20631986582389615662979396202888244025000000 : Int) = (192352392771007018646214002917195460794208761 : Int) * 4542244663422437845000 * 4542244663422437845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F02U * q11EdgeS005G017082F02U) = N3.frac (192352392771007018646214002917195460794208761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02U ^ 2) = (q11EdgeS005G017082F02U * q11EdgeS005G017082F02U) := pow_two q11EdgeS005G017082F02U
  have hBridge8 : (q11EdgeS005G017082F02U ^ 2) = N3.frac (192352392771007018646214002917195460794208761) (20631986582389615662979396202888244025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((192352392771007018646214002917195460794208761 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 20631986582389615662979396202888244025000000) * (20631986582389615662979396202888244025000000 : Int) = (213933468070324026524919627917195460794208761 : Int) * 20631986582389615662979396202888244025000000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082F02U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (213933468070324026524919627917195460794208761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082F02LogArgument = N3.frac (213933468070324026524919627917195460794208761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (213933468070324026524919627917195460794208761 : Int) * 20631986582389615662979396202888244025000000 = (213933468070324026524919627917195460794208761 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082F02U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082F02AtanArgument_exact : q11EdgeS005G017082F02U / q11EdgeS005G017082Y = q11EdgeS005G017082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G017082F02U = N3.frac (13869116510110044448181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (13869116510110044448181 : Int) * 908448932684487569 * (4645543595675000000000 : Int) = (13869116510110044448181 : Int) * 4542244663422437845000 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F02U / q11EdgeS005G017082Y) = N3.frac (13869116510110044448181) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082F02AtanArgument = N3.frac (13869116510110044448181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13869116510110044448181 : Int) * 4645543595675000000000 = (13869116510110044448181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082F02U / q11EdgeS005G017082Y) = q11EdgeS005G017082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082F02LogK : Int := 3
def q11EdgeS005G017082F02LogDown : Rat := ((1425107167785 : Rat) / 1099511627776)
def q11EdgeS005G017082F02LogUp : Rat := ((712553583893 : Rat) / 549755813888)
def q11EdgeS005G017082F02LogY : Rat := ((325595540009 : Rat) / 2524618795561)
theorem q11EdgeS005G017082F02LogK_exact : logRed q11EdgeS005G017082F02LogArgument = q11EdgeS005G017082F02LogK := by
  have hBridge1 : q11EdgeS005G017082F02LogArgument = N3.frac (213933468070324026524919627917195460794208761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20631986582389615662979396202888244025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-2431958041086494134485970921370515257687159 : Int) * 213933468070324026524919627917195460794208761 + (25217019982711052830509818685245710224942811 : Int) * 20631986582389615662979396202888244025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082F02LogArgument.num = (213933468070324026524919627917195460794208761 : Int) ∧ q11EdgeS005G017082F02LogArgument.den = (20631986582389615662979396202888244025000000 : Nat) := N3.canonical hInt2 (-2431958041086494134485970921370515257687159) (25217019982711052830509818685245710224942811) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 213933468070324026524919627917195460794208761 := by decide +kernel
  have hInt6 : (213933468070324026524919627917195460794208761 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 213933468070324026524919627917195460794208761 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 20631986582389615662979396202888244025000000 := by decide +kernel
  have hInt9 : (20631986582389615662979396202888244025000000 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 20631986582389615662979396202888244025000000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (330111785318233850607670339246211904400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (213933468070324026524919627917195460794208761 : Int) * 1 * (330111785318233850607670339246211904400000000 : Int) = (213933468070324026524919627917195460794208761 : Int) * 20631986582389615662979396202888244025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082F02LogArgument / pow2z (4 : Int)) = N3.frac (213933468070324026524919627917195460794208761) (330111785318233850607670339246211904400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (330111785318233850607670339246211904400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (213933468070324026524919627917195460794208761 : Int) * 3 ≤ (4 : Int) * 330111785318233850607670339246211904400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (330111785318233850607670339246211904400000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (213933468070324026524919627917195460794208761 : Int) * 3 < (2 : Int) * 330111785318233850607670339246211904400000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G017082F02LogArgument / pow2z (4 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 143 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 213933468070324026524919627917195460794208761 : Int) - (Nat.log2 20631986582389615662979396202888244025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G017082F02LogArgument 4 he hBridge42 hBridge46
theorem q11EdgeS005G017082F02LogDown_exact : rdn (q11EdgeS005G017082F02LogArgument / pow2z q11EdgeS005G017082F02LogK) = q11EdgeS005G017082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G017082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G017082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F02LogArgument = N3.frac (213933468070324026524919627917195460794208761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (165055892659116925303835169623105952200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (213933468070324026524919627917195460794208761 : Int) * 1 * (165055892659116925303835169623105952200000000 : Int) = (213933468070324026524919627917195460794208761 : Int) * 20631986582389615662979396202888244025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F02LogArgument / pow2z q11EdgeS005G017082F02LogK) = N3.frac (213933468070324026524919627917195460794208761) (165055892659116925303835169623105952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (165055892659116925303835169623105952200000000 : Nat) := by decide +kernel
  have hInt17 : (1425107167785 : Int) * 165055892659116925303835169623105952200000000 ≤ (213933468070324026524919627917195460794208761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (213933468070324026524919627917195460794208761 : Int) * 1099511627776 < ((1425107167785 : Int)+1) * 165055892659116925303835169623105952200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082F02LogArgument / pow2z q11EdgeS005G017082F02LogK)) = N3.frac (1425107167785) 1099511627776 := root129_rdn_cert (1425107167785 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082F02LogDown = N3.frac (1425107167785) (1099511627776) := by simp only [q11EdgeS005G017082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1425107167785 : Int) * 1099511627776 = (1425107167785 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082F02LogArgument / pow2z q11EdgeS005G017082F02LogK)) = q11EdgeS005G017082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082F02LogUp_exact : rup (q11EdgeS005G017082F02LogArgument / pow2z q11EdgeS005G017082F02LogK) = q11EdgeS005G017082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G017082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G017082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F02LogArgument = N3.frac (213933468070324026524919627917195460794208761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (165055892659116925303835169623105952200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (213933468070324026524919627917195460794208761 : Int) * 1 * (165055892659116925303835169623105952200000000 : Int) = (213933468070324026524919627917195460794208761 : Int) * 20631986582389615662979396202888244025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F02LogArgument / pow2z q11EdgeS005G017082F02LogK) = N3.frac (213933468070324026524919627917195460794208761) (165055892659116925303835169623105952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (165055892659116925303835169623105952200000000 : Nat) := by decide +kernel
  have hInt17 : ((1425107167786 : Int)-1) * 165055892659116925303835169623105952200000000 < (213933468070324026524919627917195460794208761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (213933468070324026524919627917195460794208761 : Int) * 1099511627776 ≤ (1425107167786 : Int) * 165055892659116925303835169623105952200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082F02LogArgument / pow2z q11EdgeS005G017082F02LogK)) = N3.frac (1425107167786) 1099511627776 := root129_rup_cert (1425107167786 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082F02LogUp = N3.frac (712553583893) (549755813888) := by simp only [q11EdgeS005G017082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1425107167786 : Int) * 549755813888 = (712553583893 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082F02LogArgument / pow2z q11EdgeS005G017082F02LogK)) = q11EdgeS005G017082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082F02LogY_exact : logCoordinate q11EdgeS005G017082F02LogDown = q11EdgeS005G017082F02LogY := by
  have hBridge1 : q11EdgeS005G017082F02LogDown = N3.frac (1425107167785) (1099511627776) := by simp only [q11EdgeS005G017082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1425107167785 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (325595540009 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082F02LogDown - (1 : Rat)) = N3.frac (325595540009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1425107167785 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2524618795561 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082F02LogDown + (1 : Rat)) = N3.frac (2524618795561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (325595540009 : Int) * 1099511627776 * (2524618795561 : Int) = (325595540009 : Int) * 1099511627776 * (2524618795561 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082F02LogDown - (1 : Rat)) / (q11EdgeS005G017082F02LogDown + (1 : Rat))) = N3.frac (325595540009) (2524618795561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082F02LogDown = ((q11EdgeS005G017082F02LogDown - (1 : Rat)) / (q11EdgeS005G017082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082F02LogDown = N3.frac (325595540009) (2524618795561) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (325595540009 : Int) * 2524618795561 = (325595540009 : Int) * 2524618795561 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082F02LogDown = q11EdgeS005G017082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082F02LogH0 : Rat := ((36651075925876289053374574682238240219755685099050919452972556999664994944993581778308361382256163320171867775523773995479738668 : Rat) / 36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465)
def q11EdgeS005G017082F02LogH1 : Rat := ((1925363601653397364305359793903197526808014209093245948952212507613393256538171449535834697437788288163 : Rat) / 5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665)
def q11EdgeS005G017082F02LogH2 : Rat := ((181595137484922013884539070373412651630540683235553725694551001880381452835168 : Rat) / 897176947320756720543589902092923904446333962221974191865139743949754602855865)
def q11EdgeS005G017082F02LogH3 : Rat := ((4074517483902418339853895850774745260172329887414479 : Rat) / 28152468376824234212025648849717215688918247215273813)
def q11EdgeS005G017082F02LogH4 : Rat := ((71064812792962388323832660 : Rat) / 630996306227087557017167379)
def q11EdgeS005G017082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082F02LogP1 : Rat := ((106012455673752319720081 : Rat) / 6373700062899874313304721)
def q11EdgeS005G017082F02LogP2 : Rat := ((11238640757979300404883587545900248754194646561 : Rat) / 40624052491809861777814789104931047170156200887841)
def q11EdgeS005G017082F02LogP3 : Rat := ((1191435905188506756293406182382759204481656174243818376028360249291441 : Rat) / 258925525922296311845191890935908774731986713483975235747515077618976797361)
def q11EdgeS005G017082F02LogP4 : Rat := ((126307046086913543937301606950469446308780550351965625696675781521382378654059157271709126721 : Rat) / 1650313640857323039826461019848792865186508303006488556757027241662865815458104099637302316661641281)
def q11EdgeS005G017082F02LogP5 : Rat := ((13390120124571513463592889261840469322905900222750865284921798937540439063313126115211987148192619304108195677384401 : Rat) / 10518604156536840446399840595889426898941076484304325687313812770276828427600213109664024294314856576456240722427766945787601)
def q11EdgeS005G017082F02LogP6 : Rat := ((1419519516172356460601632478047857169726087923510423166597249971656377199931105809126699047421465069169838241864660894379504679742555856481 : Rat) / 67042427974137739350790545015889289608128121403225566342966275195543281615986280950555941889843379670532071747244791978379615734174899265280456564321)
theorem q11EdgeS005G017082F02LogH6_exact : hsum (q11EdgeS005G017082F02LogY ^ 2) 6 0 = q11EdgeS005G017082F02LogH6 := by
  have hBridge1 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge8 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082F02LogH5_exact : hsum (q11EdgeS005G017082F02LogY ^ 2) 5 1 = q11EdgeS005G017082F02LogH5 := by
  have hBridge1 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge8 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (106012455673752319720081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6373700062899874313304721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH6)) = q11EdgeS005G017082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F02LogY ^ 2) 5 0 q11EdgeS005G017082F02LogH6 q11EdgeS005G017082F02LogH5 q11EdgeS005G017082F02LogH6_exact hBridge32
theorem q11EdgeS005G017082F02LogH4_exact : hsum (q11EdgeS005G017082F02LogY ^ 2) 4 2 = q11EdgeS005G017082F02LogH4 := by
  have hBridge1 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge8 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F02LogH4 = N3.frac (71064812792962388323832660) (630996306227087557017167379) := by simp only [q11EdgeS005G017082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70110700691898617446351931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (106012455673752319720081 : Int) * (1 : Int) * (70110700691898617446351931 : Int) = (106012455673752319720081 : Int) * 6373700062899874313304721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH5) = N3.frac (106012455673752319720081) (70110700691898617446351931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70110700691898617446351931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (630996306227087557017167379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70110700691898617446351931 + (106012455673752319720081 : Int) * 9) * (630996306227087557017167379 : Int) = (71064812792962388323832660 : Int) * 9 * 70110700691898617446351931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH5)) = N3.frac (71064812792962388323832660) (630996306227087557017167379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (630996306227087557017167379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (630996306227087557017167379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71064812792962388323832660 : Int) * 630996306227087557017167379 = (71064812792962388323832660 : Int) * 630996306227087557017167379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH5)) = q11EdgeS005G017082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F02LogY ^ 2) 4 1 q11EdgeS005G017082F02LogH5 q11EdgeS005G017082F02LogH4 q11EdgeS005G017082F02LogH5_exact hBridge32
theorem q11EdgeS005G017082F02LogH3_exact : hsum (q11EdgeS005G017082F02LogY ^ 2) 3 3 = q11EdgeS005G017082F02LogH3 := by
  have hBridge1 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge8 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F02LogH3 = N3.frac (4074517483902418339853895850774745260172329887414479) (28152468376824234212025648849717215688918247215273813) := by simp only [q11EdgeS005G017082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F02LogH4 = N3.frac (71064812792962388323832660) (630996306227087557017167379) := by simp only [q11EdgeS005G017082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (630996306227087557017167379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4021781196689176316003664121388173669845463887896259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (106012455673752319720081 : Int) * (71064812792962388323832660 : Int) * (4021781196689176316003664121388173669845463887896259 : Int) = (7533755316177431978604532769510227189552285645460 : Int) * 6373700062899874313304721 * 630996306227087557017167379 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH4) = N3.frac (7533755316177431978604532769510227189552285645460) (4021781196689176316003664121388173669845463887896259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4021781196689176316003664121388173669845463887896259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28152468376824234212025648849717215688918247215273813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4021781196689176316003664121388173669845463887896259 + (7533755316177431978604532769510227189552285645460 : Int) * 7) * (28152468376824234212025648849717215688918247215273813 : Int) = (4074517483902418339853895850774745260172329887414479 : Int) * 7 * 4021781196689176316003664121388173669845463887896259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH4)) = N3.frac (4074517483902418339853895850774745260172329887414479) (28152468376824234212025648849717215688918247215273813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28152468376824234212025648849717215688918247215273813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28152468376824234212025648849717215688918247215273813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4074517483902418339853895850774745260172329887414479 : Int) * 28152468376824234212025648849717215688918247215273813 = (4074517483902418339853895850774745260172329887414479 : Int) * 28152468376824234212025648849717215688918247215273813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH4)) = q11EdgeS005G017082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F02LogY ^ 2) 3 2 q11EdgeS005G017082F02LogH4 q11EdgeS005G017082F02LogH3 q11EdgeS005G017082F02LogH4_exact hBridge32
theorem q11EdgeS005G017082F02LogH2_exact : hsum (q11EdgeS005G017082F02LogY ^ 2) 2 4 = q11EdgeS005G017082F02LogH2 := by
  have hBridge1 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge8 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F02LogH2 = N3.frac (181595137484922013884539070373412651630540683235553725694551001880381452835168) (897176947320756720543589902092923904446333962221974191865139743949754602855865) := by simp only [q11EdgeS005G017082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F02LogH3 = N3.frac (4074517483902418339853895850774745260172329887414479) (28152468376824234212025648849717215688918247215273813) := by simp only [q11EdgeS005G017082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28152468376824234212025648849717215688918247215273813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (179435389464151344108717980418584780889266792444394838373027948789950920571173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (106012455673752319720081 : Int) * (4074517483902418339853895850774745260172329887414479 : Int) * (179435389464151344108717980418584780889266792444394838373027948789950920571173 : Int) = (431949604154133955164217990965574148254778158231777464304610618086106452799 : Int) * 6373700062899874313304721 * 28152468376824234212025648849717215688918247215273813 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH3) = N3.frac (431949604154133955164217990965574148254778158231777464304610618086106452799) (179435389464151344108717980418584780889266792444394838373027948789950920571173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (179435389464151344108717980418584780889266792444394838373027948789950920571173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (897176947320756720543589902092923904446333962221974191865139743949754602855865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 179435389464151344108717980418584780889266792444394838373027948789950920571173 + (431949604154133955164217990965574148254778158231777464304610618086106452799 : Int) * 5) * (897176947320756720543589902092923904446333962221974191865139743949754602855865 : Int) = (181595137484922013884539070373412651630540683235553725694551001880381452835168 : Int) * 5 * 179435389464151344108717980418584780889266792444394838373027948789950920571173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH3)) = N3.frac (181595137484922013884539070373412651630540683235553725694551001880381452835168) (897176947320756720543589902092923904446333962221974191865139743949754602855865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (897176947320756720543589902092923904446333962221974191865139743949754602855865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (897176947320756720543589902092923904446333962221974191865139743949754602855865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (181595137484922013884539070373412651630540683235553725694551001880381452835168 : Int) * 897176947320756720543589902092923904446333962221974191865139743949754602855865 = (181595137484922013884539070373412651630540683235553725694551001880381452835168 : Int) * 897176947320756720543589902092923904446333962221974191865139743949754602855865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH3)) = q11EdgeS005G017082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F02LogY ^ 2) 2 3 q11EdgeS005G017082F02LogH3 q11EdgeS005G017082F02LogH2 q11EdgeS005G017082F02LogH3_exact hBridge32
theorem q11EdgeS005G017082F02LogH1_exact : hsum (q11EdgeS005G017082F02LogY ^ 2) 1 5 = q11EdgeS005G017082F02LogH1 := by
  have hBridge1 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge8 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F02LogH1 = N3.frac (1925363601653397364305359793903197526808014209093245948952212507613393256538171449535834697437788288163) (5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665) := by simp only [q11EdgeS005G017082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F02LogH2 = N3.frac (181595137484922013884539070373412651630540683235553725694551001880381452835168) (897176947320756720543589902092923904446333962221974191865139743949754602855865) := by simp only [q11EdgeS005G017082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (897176947320756720543589902092923904446333962221974191865139743949754602855865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (106012455673752319720081 : Int) * (181595137484922013884539070373412651630540683235553725694551001880381452835168 : Int) * (5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 : Int) = (19251346463189253305797315977841767517597119120751665897846043492783239684061214454750521693592608608 : Int) * 6373700062899874313304721 * 897176947320756720543589902092923904446333962221974191865139743949754602855865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH2) = N3.frac (19251346463189253305797315977841767517597119120751665897846043492783239684061214454750521693592608608) (5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 + (19251346463189253305797315977841767517597119120751665897846043492783239684061214454750521693592608608 : Int) * 3) * (5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 : Int) = (1925363601653397364305359793903197526808014209093245948952212507613393256538171449535834697437788288163 : Int) * 3 * 5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH2)) = N3.frac (1925363601653397364305359793903197526808014209093245948952212507613393256538171449535834697437788288163) (5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1925363601653397364305359793903197526808014209093245948952212507613393256538171449535834697437788288163 : Int) * 5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 = (1925363601653397364305359793903197526808014209093245948952212507613393256538171449535834697437788288163 : Int) * 5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH2)) = q11EdgeS005G017082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F02LogY ^ 2) 1 4 q11EdgeS005G017082F02LogH2 q11EdgeS005G017082F02LogH1 q11EdgeS005G017082F02LogH2_exact hBridge32
theorem q11EdgeS005G017082F02LogH0_exact : hsum (q11EdgeS005G017082F02LogY ^ 2) 0 6 = q11EdgeS005G017082F02LogH0 := by
  have hBridge1 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge8 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F02LogH0 = N3.frac (36651075925876289053374574682238240219755685099050919452972556999664994944993581778308361382256163320171867775523773995479738668) (36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465) := by simp only [q11EdgeS005G017082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F02LogH1 = N3.frac (1925363601653397364305359793903197526808014209093245948952212507613393256538171449535834697437788288163) (5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665) := by simp only [q11EdgeS005G017082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (106012455673752319720081 : Int) * (1925363601653397364305359793903197526808014209093245948952212507613393256538171449535834697437788288163 : Int) * (36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 : Int) = (204112523476136906599127017481376014924855080936430946430195750655784443358843353322517202455185282750993672311561528325701203 : Int) * 6373700062899874313304721 * 5718336765570624332998687433776067277871251269917482849163099392361830050562330705243252527232587038665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH1) = N3.frac (204112523476136906599127017481376014924855080936430946430195750655784443358843353322517202455185282750993672311561528325701203) (36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 + (204112523476136906599127017481376014924855080936430946430195750655784443358843353322517202455185282750993672311561528325701203 : Int) * 1) * (36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 : Int) = (36651075925876289053374574682238240219755685099050919452972556999664994944993581778308361382256163320171867775523773995479738668 : Int) * 1 * 36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH1)) = N3.frac (36651075925876289053374574682238240219755685099050919452972556999664994944993581778308361382256163320171867775523773995479738668) (36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36651075925876289053374574682238240219755685099050919452972556999664994944993581778308361382256163320171867775523773995479738668 : Int) * 36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 = (36651075925876289053374574682238240219755685099050919452972556999664994944993581778308361382256163320171867775523773995479738668 : Int) * 36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082F02LogY ^ 2) * q11EdgeS005G017082F02LogH1)) = q11EdgeS005G017082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F02LogY ^ 2) 0 5 q11EdgeS005G017082F02LogH1 q11EdgeS005G017082F02LogH0 q11EdgeS005G017082F02LogH1_exact hBridge32
theorem q11EdgeS005G017082F02LogP0_exact : (q11EdgeS005G017082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082F02LogP0 := by
  have hBridge1 : q11EdgeS005G017082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082F02LogP1_exact : (q11EdgeS005G017082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082F02LogP1 := by
  have hBridge1 : q11EdgeS005G017082F02LogP1 = N3.frac (106012455673752319720081) (6373700062899874313304721) := by simp only [q11EdgeS005G017082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge10 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (106012455673752319720081 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 1 * 6373700062899874313304721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F02LogP0 * (q11EdgeS005G017082F02LogY ^ 2)) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (106012455673752319720081 : Int) * 6373700062899874313304721 = (106012455673752319720081 : Int) * 6373700062899874313304721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F02LogP0 * (q11EdgeS005G017082F02LogY ^ 2)) = q11EdgeS005G017082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F02LogY ^ 2) 0 q11EdgeS005G017082F02LogP0 q11EdgeS005G017082F02LogP1 q11EdgeS005G017082F02LogP0_exact hBridge19
theorem q11EdgeS005G017082F02LogP2_exact : (q11EdgeS005G017082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082F02LogP2 := by
  have hBridge1 : q11EdgeS005G017082F02LogP2 = N3.frac (11238640757979300404883587545900248754194646561) (40624052491809861777814789104931047170156200887841) := by simp only [q11EdgeS005G017082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F02LogP1 = N3.frac (106012455673752319720081) (6373700062899874313304721) := by simp only [q11EdgeS005G017082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge10 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge9.trans hBridge8
  have hInt11 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40624052491809861777814789104931047170156200887841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (106012455673752319720081 : Int) * (106012455673752319720081 : Int) * (40624052491809861777814789104931047170156200887841 : Int) = (11238640757979300404883587545900248754194646561 : Int) * 6373700062899874313304721 * 6373700062899874313304721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F02LogP1 * (q11EdgeS005G017082F02LogY ^ 2)) = N3.frac (11238640757979300404883587545900248754194646561) (40624052491809861777814789104931047170156200887841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40624052491809861777814789104931047170156200887841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40624052491809861777814789104931047170156200887841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11238640757979300404883587545900248754194646561 : Int) * 40624052491809861777814789104931047170156200887841 = (11238640757979300404883587545900248754194646561 : Int) * 40624052491809861777814789104931047170156200887841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F02LogP1 * (q11EdgeS005G017082F02LogY ^ 2)) = q11EdgeS005G017082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F02LogY ^ 2) 1 q11EdgeS005G017082F02LogP1 q11EdgeS005G017082F02LogP2 q11EdgeS005G017082F02LogP1_exact hBridge19
theorem q11EdgeS005G017082F02LogP3_exact : (q11EdgeS005G017082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082F02LogP3 := by
  have hBridge1 : q11EdgeS005G017082F02LogP3 = N3.frac (1191435905188506756293406182382759204481656174243818376028360249291441) (258925525922296311845191890935908774731986713483975235747515077618976797361) := by simp only [q11EdgeS005G017082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F02LogP2 = N3.frac (11238640757979300404883587545900248754194646561) (40624052491809861777814789104931047170156200887841) := by simp only [q11EdgeS005G017082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge10 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge9.trans hBridge8
  have hInt11 : (40624052491809861777814789104931047170156200887841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (258925525922296311845191890935908774731986713483975235747515077618976797361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11238640757979300404883587545900248754194646561 : Int) * (106012455673752319720081 : Int) * (258925525922296311845191890935908774731986713483975235747515077618976797361 : Int) = (1191435905188506756293406182382759204481656174243818376028360249291441 : Int) * 40624052491809861777814789104931047170156200887841 * 6373700062899874313304721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F02LogP2 * (q11EdgeS005G017082F02LogY ^ 2)) = N3.frac (1191435905188506756293406182382759204481656174243818376028360249291441) (258925525922296311845191890935908774731986713483975235747515077618976797361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258925525922296311845191890935908774731986713483975235747515077618976797361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (258925525922296311845191890935908774731986713483975235747515077618976797361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1191435905188506756293406182382759204481656174243818376028360249291441 : Int) * 258925525922296311845191890935908774731986713483975235747515077618976797361 = (1191435905188506756293406182382759204481656174243818376028360249291441 : Int) * 258925525922296311845191890935908774731986713483975235747515077618976797361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F02LogP2 * (q11EdgeS005G017082F02LogY ^ 2)) = q11EdgeS005G017082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F02LogY ^ 2) 2 q11EdgeS005G017082F02LogP2 q11EdgeS005G017082F02LogP3 q11EdgeS005G017082F02LogP2_exact hBridge19
theorem q11EdgeS005G017082F02LogP4_exact : (q11EdgeS005G017082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082F02LogP4 := by
  have hBridge1 : q11EdgeS005G017082F02LogP4 = N3.frac (126307046086913543937301606950469446308780550351965625696675781521382378654059157271709126721) (1650313640857323039826461019848792865186508303006488556757027241662865815458104099637302316661641281) := by simp only [q11EdgeS005G017082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F02LogP3 = N3.frac (1191435905188506756293406182382759204481656174243818376028360249291441) (258925525922296311845191890935908774731986713483975235747515077618976797361) := by simp only [q11EdgeS005G017082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge10 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge9.trans hBridge8
  have hInt11 : (258925525922296311845191890935908774731986713483975235747515077618976797361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1650313640857323039826461019848792865186508303006488556757027241662865815458104099637302316661641281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1191435905188506756293406182382759204481656174243818376028360249291441 : Int) * (106012455673752319720081 : Int) * (1650313640857323039826461019848792865186508303006488556757027241662865815458104099637302316661641281 : Int) = (126307046086913543937301606950469446308780550351965625696675781521382378654059157271709126721 : Int) * 258925525922296311845191890935908774731986713483975235747515077618976797361 * 6373700062899874313304721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F02LogP3 * (q11EdgeS005G017082F02LogY ^ 2)) = N3.frac (126307046086913543937301606950469446308780550351965625696675781521382378654059157271709126721) (1650313640857323039826461019848792865186508303006488556757027241662865815458104099637302316661641281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1650313640857323039826461019848792865186508303006488556757027241662865815458104099637302316661641281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1650313640857323039826461019848792865186508303006488556757027241662865815458104099637302316661641281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (126307046086913543937301606950469446308780550351965625696675781521382378654059157271709126721 : Int) * 1650313640857323039826461019848792865186508303006488556757027241662865815458104099637302316661641281 = (126307046086913543937301606950469446308780550351965625696675781521382378654059157271709126721 : Int) * 1650313640857323039826461019848792865186508303006488556757027241662865815458104099637302316661641281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F02LogP3 * (q11EdgeS005G017082F02LogY ^ 2)) = q11EdgeS005G017082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F02LogY ^ 2) 3 q11EdgeS005G017082F02LogP3 q11EdgeS005G017082F02LogP4 q11EdgeS005G017082F02LogP3_exact hBridge19
theorem q11EdgeS005G017082F02LogP5_exact : (q11EdgeS005G017082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082F02LogP5 := by
  have hBridge1 : q11EdgeS005G017082F02LogP5 = N3.frac (13390120124571513463592889261840469322905900222750865284921798937540439063313126115211987148192619304108195677384401) (10518604156536840446399840595889426898941076484304325687313812770276828427600213109664024294314856576456240722427766945787601) := by simp only [q11EdgeS005G017082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F02LogP4 = N3.frac (126307046086913543937301606950469446308780550351965625696675781521382378654059157271709126721) (1650313640857323039826461019848792865186508303006488556757027241662865815458104099637302316661641281) := by simp only [q11EdgeS005G017082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge10 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge9.trans hBridge8
  have hInt11 : (1650313640857323039826461019848792865186508303006488556757027241662865815458104099637302316661641281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10518604156536840446399840595889426898941076484304325687313812770276828427600213109664024294314856576456240722427766945787601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (126307046086913543937301606950469446308780550351965625696675781521382378654059157271709126721 : Int) * (106012455673752319720081 : Int) * (10518604156536840446399840595889426898941076484304325687313812770276828427600213109664024294314856576456240722427766945787601 : Int) = (13390120124571513463592889261840469322905900222750865284921798937540439063313126115211987148192619304108195677384401 : Int) * 1650313640857323039826461019848792865186508303006488556757027241662865815458104099637302316661641281 * 6373700062899874313304721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F02LogP4 * (q11EdgeS005G017082F02LogY ^ 2)) = N3.frac (13390120124571513463592889261840469322905900222750865284921798937540439063313126115211987148192619304108195677384401) (10518604156536840446399840595889426898941076484304325687313812770276828427600213109664024294314856576456240722427766945787601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10518604156536840446399840595889426898941076484304325687313812770276828427600213109664024294314856576456240722427766945787601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10518604156536840446399840595889426898941076484304325687313812770276828427600213109664024294314856576456240722427766945787601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13390120124571513463592889261840469322905900222750865284921798937540439063313126115211987148192619304108195677384401 : Int) * 10518604156536840446399840595889426898941076484304325687313812770276828427600213109664024294314856576456240722427766945787601 = (13390120124571513463592889261840469322905900222750865284921798937540439063313126115211987148192619304108195677384401 : Int) * 10518604156536840446399840595889426898941076484304325687313812770276828427600213109664024294314856576456240722427766945787601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F02LogP4 * (q11EdgeS005G017082F02LogY ^ 2)) = q11EdgeS005G017082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F02LogY ^ 2) 4 q11EdgeS005G017082F02LogP4 q11EdgeS005G017082F02LogP5 q11EdgeS005G017082F02LogP4_exact hBridge19
theorem q11EdgeS005G017082F02LogP6_exact : (q11EdgeS005G017082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082F02LogP6 := by
  have hBridge1 : q11EdgeS005G017082F02LogP6 = N3.frac (1419519516172356460601632478047857169726087923510423166597249971656377199931105809126699047421465069169838241864660894379504679742555856481) (67042427974137739350790545015889289608128121403225566342966275195543281615986280950555941889843379670532071747244791978379615734174899265280456564321) := by simp only [q11EdgeS005G017082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F02LogP5 = N3.frac (13390120124571513463592889261840469322905900222750865284921798937540439063313126115211987148192619304108195677384401) (10518604156536840446399840595889426898941076484304325687313812770276828427600213109664024294314856576456240722427766945787601) := by simp only [q11EdgeS005G017082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge10 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge9.trans hBridge8
  have hInt11 : (10518604156536840446399840595889426898941076484304325687313812770276828427600213109664024294314856576456240722427766945787601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (67042427974137739350790545015889289608128121403225566342966275195543281615986280950555941889843379670532071747244791978379615734174899265280456564321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13390120124571513463592889261840469322905900222750865284921798937540439063313126115211987148192619304108195677384401 : Int) * (106012455673752319720081 : Int) * (67042427974137739350790545015889289608128121403225566342966275195543281615986280950555941889843379670532071747244791978379615734174899265280456564321 : Int) = (1419519516172356460601632478047857169726087923510423166597249971656377199931105809126699047421465069169838241864660894379504679742555856481 : Int) * 10518604156536840446399840595889426898941076484304325687313812770276828427600213109664024294314856576456240722427766945787601 * 6373700062899874313304721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F02LogP5 * (q11EdgeS005G017082F02LogY ^ 2)) = N3.frac (1419519516172356460601632478047857169726087923510423166597249971656377199931105809126699047421465069169838241864660894379504679742555856481) (67042427974137739350790545015889289608128121403225566342966275195543281615986280950555941889843379670532071747244791978379615734174899265280456564321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67042427974137739350790545015889289608128121403225566342966275195543281615986280950555941889843379670532071747244791978379615734174899265280456564321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (67042427974137739350790545015889289608128121403225566342966275195543281615986280950555941889843379670532071747244791978379615734174899265280456564321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1419519516172356460601632478047857169726087923510423166597249971656377199931105809126699047421465069169838241864660894379504679742555856481 : Int) * 67042427974137739350790545015889289608128121403225566342966275195543281615986280950555941889843379670532071747244791978379615734174899265280456564321 = (1419519516172356460601632478047857169726087923510423166597249971656377199931105809126699047421465069169838241864660894379504679742555856481 : Int) * 67042427974137739350790545015889289608128121403225566342966275195543281615986280950555941889843379670532071747244791978379615734174899265280456564321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F02LogP5 * (q11EdgeS005G017082F02LogY ^ 2)) = q11EdgeS005G017082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F02LogY ^ 2) 5 q11EdgeS005G017082F02LogP5 q11EdgeS005G017082F02LogP6 q11EdgeS005G017082F02LogP5_exact hBridge19
def q11EdgeS005G017082F02LogPositive : QI := ⟨((1285781240397 : Rat) / 549755813888), ((321445310101 : Rat) / 137438953472)⟩
theorem q11EdgeS005G017082F02LogPositive_exact : logPos q11EdgeS005G017082F02LogArgument q11EdgeS005G017082F02LogK = q11EdgeS005G017082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082F02LogArgument q11EdgeS005G017082F02LogK q11EdgeS005G017082F02LogDown q11EdgeS005G017082F02LogUp q11EdgeS005G017082F02LogY q11EdgeS005G017082F02LogH0 q11EdgeS005G017082F02LogP6 q11EdgeS005G017082F02LogPositive
    q11EdgeS005G017082F02LogDown_exact q11EdgeS005G017082F02LogUp_exact q11EdgeS005G017082F02LogY_exact q11EdgeS005G017082F02LogH0_exact q11EdgeS005G017082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F02LogDown = N3.frac (1425107167785) (1099511627776) := by simp only [q11EdgeS005G017082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082F02LogUp = N3.frac (712553583893) (549755813888) := by simp only [q11EdgeS005G017082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082F02LogY = N3.frac (325595540009) (2524618795561) := by simp only [q11EdgeS005G017082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082F02LogH0 = N3.frac (36651075925876289053374574682238240219755685099050919452972556999664994944993581778308361382256163320171867775523773995479738668) (36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465) := by simp only [q11EdgeS005G017082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082F02LogP6 = N3.frac (1419519516172356460601632478047857169726087923510423166597249971656377199931105809126699047421465069169838241864660894379504679742555856481) (67042427974137739350790545015889289608128121403225566342966275195543281615986280950555941889843379670532071747244791978379615734174899265280456564321) := by simp only [q11EdgeS005G017082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1425107167785 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2524618795561 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2524618795561 ≤ (325595540009 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G017082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (325595540009 : Int) * (36651075925876289053374574682238240219755685099050919452972556999664994944993581778308361382256163320171867775523773995479738668 : Int) * (92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865 : Int) = (11933426857996549990862470067414059405141215119873238772678562576563456861209440510147413446775617166999857651061808786875897036625658368012 : Int) * 2524618795561 * 36446963402400152146775447664756864204830830018114488506542361249009210501634738424985844179800978037420874103212212467154037465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogH0) = N3.frac (11933426857996549990862470067414059405141215119873238772678562576563456861209440510147413446775617166999857651061808786875897036625658368012) (92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (11933426857996549990862470067414059405141215119873238772678562576563456861209440510147413446775617166999857651061808786875897036625658368012 : Int) * (92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865 : Int) = (23866853715993099981724940134828118810282430239746477545357125153126913722418881020294826893551234333999715302123617573751794073251316736024 : Int) * 1 * 92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogH0)) = N3.frac (23866853715993099981724940134828118810282430239746477545357125153126913722418881020294826893551234333999715302123617573751794073251316736024) (92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (67042427974137739350790545015889289608128121403225566342966275195543281615986280950555941889843379670532071747244791978379615734174899265280456564321 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (169256573763552712777308179831201169937792331532784914521181617128214949388396718336492300207288299322748311978551183544686739827246638929230850076288259145779081 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (325595540009 : Int) * (1419519516172356460601632478047857169726087923510423166597249971656377199931105809126699047421465069169838241864660894379504679742555856481 : Int) * (169256573763552712777308179831201169937792331532784914521181617128214949388396718336492300207288299322748311978551183544686739827246638929230850076288259145779081 : Int) = (462189223421452810507628459716944893322267964070389717868335375535818078600163753519124457044817818214284019695103414999159739182720077188776697448329 : Int) * 2524618795561 * 67042427974137739350790545015889289608128121403225566342966275195543281615986280950555941889843379670532071747244791978379615734174899265280456564321 := by decide +kernel
  have hBridge31 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogP6) = N3.frac (462189223421452810507628459716944893322267964070389717868335375535818078600163753519124457044817818214284019695103414999159739182720077188776697448329) (169256573763552712777308179831201169937792331532784914521181617128214949388396718336492300207288299322748311978551183544686739827246638929230850076288259145779081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2524618795561 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (325595540009 : Int) * (325595540009 : Int) * (6373700062899874313304721 : Int) = (106012455673752319720081 : Int) * 2524618795561 * 2524618795561 := by decide +kernel
  have hBridge36 : (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) = N3.frac (106012455673752319720081) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G017082F02LogY ^ 2) = (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogY) := pow_two q11EdgeS005G017082F02LogY
  have hBridge38 : (q11EdgeS005G017082F02LogY ^ 2) = N3.frac (106012455673752319720081) (6373700062899874313304721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6373700062899874313304721 - (106012455673752319720081 : Int) * 1) * (6373700062899874313304721 : Int) = (6267687607226121993584640 : Int) * 1 * 6373700062899874313304721 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G017082F02LogY ^ 2)) = N3.frac (6267687607226121993584640) (6373700062899874313304721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (169256573763552712777308179831201169937792331532784914521181617128214949388396718336492300207288299322748311978551183544686739827246638929230850076288259145779081 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6373700062899874313304721 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (166441363627129056493217379824459851008109057368905781633836421530991155487890845181718769256570928646718688296411206852471403502168956930933639478236643632087040 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6267687607226121993584640 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (462189223421452810507628459716944893322267964070389717868335375535818078600163753519124457044817818214284019695103414999159739182720077188776697448329 : Int) * 6373700062899874313304721 * (166441363627129056493217379824459851008109057368905781633836421530991155487890845181718769256570928646718688296411206852471403502168956930933639478236643632087040 : Int) = (462189223421452810507628459716944893322267964070389717868335375535818078600163753519124457044817818214284019695103414999159739182720077188776697448329 : Int) * 169256573763552712777308179831201169937792331532784914521181617128214949388396718336492300207288299322748311978551183544686739827246638929230850076288259145779081 * (6267687607226121993584640 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogP6) / ((1 : Rat) - (q11EdgeS005G017082F02LogY ^ 2))) = N3.frac (462189223421452810507628459716944893322267964070389717868335375535818078600163753519124457044817818214284019695103414999159739182720077188776697448329) (166441363627129056493217379824459851008109057368905781633836421530991155487890845181718769256570928646718688296411206852471403502168956930933639478236643632087040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (166441363627129056493217379824459851008109057368905781633836421530991155487890845181718769256570928646718688296411206852471403502168956930933639478236643632087040 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (83220681813564528246608689912229925504054528684452890816918210765495577743945422590859384628285464323359344148205603426235701751084478465466819739118321816043520 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (462189223421452810507628459716944893322267964070389717868335375535818078600163753519124457044817818214284019695103414999159739182720077188776697448329 : Int) * (83220681813564528246608689912229925504054528684452890816918210765495577743945422590859384628285464323359344148205603426235701751084478465466819739118321816043520 : Int) = (462189223421452810507628459716944893322267964070389717868335375535818078600163753519124457044817818214284019695103414999159739182720077188776697448329 : Int) * 1 * 166441363627129056493217379824459851008109057368905781633836421530991155487890845181718769256570928646718688296411206852471403502168956930933639478236643632087040 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogP6) / ((1 : Rat) - (q11EdgeS005G017082F02LogY ^ 2)))) = N3.frac (462189223421452810507628459716944893322267964070389717868335375535818078600163753519124457044817818214284019695103414999159739182720077188776697448329) (83220681813564528246608689912229925504054528684452890816918210765495577743945422590859384628285464323359344148205603426235701751084478465466819739118321816043520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G017082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G017082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G017082F02LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G017082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((712553583893 : Int) * 1099511627776 - (1425107167785 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G017082F02LogUp - q11EdgeS005G017082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1425107167785 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1425107167785 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1425107167785 : Int) = (1 : Int) * 1099511627776 * (1425107167785 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G017082F02LogUp - q11EdgeS005G017082F02LogDown) / q11EdgeS005G017082F02LogDown) = N3.frac (1) (1425107167785) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (83220681813564528246608689912229925504054528684452890816918210765495577743945422590859384628285464323359344148205603426235701751084478465466819739118321816043520 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((23866853715993099981724940134828118810282430239746477545357125153126913722418881020294826893551234333999715302123617573751794073251316736024 : Int) * 83220681813564528246608689912229925504054528684452890816918210765495577743945422590859384628285464323359344148205603426235701751084478465466819739118321816043520 - (462189223421452810507628459716944893322267964070389717868335375535818078600163753519124457044817818214284019695103414999159739182720077188776697448329 : Int) * 92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865) * (915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720 : Int) = (237444417866675713773828569663008503382382596842897591336300467141627384051099868113312368556901208685567140334417948125560070846617909605969031328348300125498653 : Int) * 92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865 * 83220681813564528246608689912229925504054528684452890816918210765495577743945422590859384628285464323359344148205603426235701751084478465466819739118321816043520 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogP6) / ((1 : Rat) - (q11EdgeS005G017082F02LogY ^ 2))))) = N3.frac (237444417866675713773828569663008503382382596842897591336300467141627384051099868113312368556901208685567140334417948125560070846617909605969031328348300125498653) (915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G017082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (87301969523354512282628592399075429968318921616457157038316757051510940092411007738061259356607447391219404757524646538600227285569120704663755143194345472000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((237444417866675713773828569663008503382382596842897591336300467141627384051099868113312368556901208685567140334417948125560070846617909605969031328348300125498653 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720) * (87301969523354512282628592399075429968318921616457157038316757051510940092411007738061259356607447391219404757524646538600227285569120704663755143194345472000000000000000000000 : Int) = (204183806386678551527883329449529073183555108911617624175679956127647479687612628170144189175007260752977253691420444593605053676990924502831553237554678164299869529719516307597 : Int) * 915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogP6) / ((1 : Rat) - (q11EdgeS005G017082F02LogY ^ 2))))) + ((q11EdgeS005G017082F02LogK : Rat) * L2.lo)) = N3.frac (204183806386678551527883329449529073183555108911617624175679956127647479687612628170144189175007260752977253691420444593605053676990924502831553237554678164299869529719516307597) (87301969523354512282628592399075429968318921616457157038316757051510940092411007738061259356607447391219404757524646538600227285569120704663755143194345472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (83220681813564528246608689912229925504054528684452890816918210765495577743945422590859384628285464323359344148205603426235701751084478465466819739118321816043520 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((23866853715993099981724940134828118810282430239746477545357125153126913722418881020294826893551234333999715302123617573751794073251316736024 : Int) * 83220681813564528246608689912229925504054528684452890816918210765495577743945422590859384628285464323359344148205603426235701751084478465466819739118321816043520 + (462189223421452810507628459716944893322267964070389717868335375535818078600163753519124457044817818214284019695103414999159739182720077188776697448329 : Int) * 92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865) * (915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720 : Int) = (237444417876843876689100531494176329496155384495987486545849040934730762312887865842515971134321946740553132335132196558852345976599423867988873026501387469361891 : Int) * 92014688846823318689355379173325064616707244078092123785590553725098592621232605944045048081683967097523300765291431840012454338346569692865 * 83220681813564528246608689912229925504054528684452890816918210765495577743945422590859384628285464323359344148205603426235701751084478465466819739118321816043520 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogP6) / ((1 : Rat) - (q11EdgeS005G017082F02LogY ^ 2))))) = N3.frac (237444417876843876689100531494176329496155384495987486545849040934730762312887865842515971134321946740553132335132196558852345976599423867988873026501387469361891) (915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1425107167785 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((237444417876843876689100531494176329496155384495987486545849040934730762312887865842515971134321946740553132335132196558852345976599423867988873026501387469361891 : Int) * 1425107167785 + (1 : Int) * 915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720) * (915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720 : Int) = (237444417877486233643470517903438599564974459613670636790049383839390949975997277486954435675154094956363700747034412879884307936887918144037560708402516513952483 : Int) * 915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720 * 1425107167785 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogP6) / ((1 : Rat) - (q11EdgeS005G017082F02LogY ^ 2))))) + ((q11EdgeS005G017082F02LogUp - q11EdgeS005G017082F02LogDown) / q11EdgeS005G017082F02LogDown)) = N3.frac (237444417877486233643470517903438599564974459613670636790049383839390949975997277486954435675154094956363700747034412879884307936887918144037560708402516513952483) (915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G017082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (87301969523354512282628592399075429968318921616457157038316757051510940092411007738061259356607447391219404757524646538600227285569120704663755143194345472000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((237444417877486233643470517903438599564974459613670636790049383839390949975997277486954435675154094956363700747034412879884307936887918144037560708402516513952483 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720) * (87301969523354512282628592399075429968318921616457157038316757051510940092411007738061259356607447391219404757524646538600227285569120704663755143194345472000000000000000000000 : Int) = (204183806387709523042812932143113298419945217929740929782081658640803465645888967732455687929871293995803231026906845682033083256836428639025239488035330418196032998213064187763 : Int) * 915427499949209810712695589034529180544599815528981798986100318420451355183399648499453230911140107556952785630261637688592719261929263120135017130301539976478720 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogP6) / ((1 : Rat) - (q11EdgeS005G017082F02LogY ^ 2))))) + ((q11EdgeS005G017082F02LogUp - q11EdgeS005G017082F02LogDown) / q11EdgeS005G017082F02LogDown)) + ((q11EdgeS005G017082F02LogK : Rat) * L2.hi)) = N3.frac (204183806387709523042812932143113298419945217929740929782081658640803465645888967732455687929871293995803231026906845682033083256836428639025239488035330418196032998213064187763) (87301969523354512282628592399075429968318921616457157038316757051510940092411007738061259356607447391219404757524646538600227285569120704663755143194345472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (87301969523354512282628592399075429968318921616457157038316757051510940092411007738061259356607447391219404757524646538600227285569120704663755143194345472000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2571562480794 : Int) * 87301969523354512282628592399075429968318921616457157038316757051510940092411007738061259356607447391219404757524646538600227285569120704663755143194345472000000000000000000000 ≤ (204183806386678551527883329449529073183555108911617624175679956127647479687612628170144189175007260752977253691420444593605053676990924502831553237554678164299869529719516307597 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (204183806386678551527883329449529073183555108911617624175679956127647479687612628170144189175007260752977253691420444593605053676990924502831553237554678164299869529719516307597 : Int) * 1099511627776 < ((2571562480794 : Int)+1) * 87301969523354512282628592399075429968318921616457157038316757051510940092411007738061259356607447391219404757524646538600227285569120704663755143194345472000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogP6) / ((1 : Rat) - (q11EdgeS005G017082F02LogY ^ 2))))) + ((q11EdgeS005G017082F02LogK : Rat) * L2.lo))) = N3.frac (2571562480794) 1099511627776 := root129_rdn_cert (2571562480794 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (87301969523354512282628592399075429968318921616457157038316757051510940092411007738061259356607447391219404757524646538600227285569120704663755143194345472000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2571562480808 : Int)-1) * 87301969523354512282628592399075429968318921616457157038316757051510940092411007738061259356607447391219404757524646538600227285569120704663755143194345472000000000000000000000 < (204183806387709523042812932143113298419945217929740929782081658640803465645888967732455687929871293995803231026906845682033083256836428639025239488035330418196032998213064187763 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (204183806387709523042812932143113298419945217929740929782081658640803465645888967732455687929871293995803231026906845682033083256836428639025239488035330418196032998213064187763 : Int) * 1099511627776 ≤ (2571562480808 : Int) * 87301969523354512282628592399075429968318921616457157038316757051510940092411007738061259356607447391219404757524646538600227285569120704663755143194345472000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogP6) / ((1 : Rat) - (q11EdgeS005G017082F02LogY ^ 2))))) + ((q11EdgeS005G017082F02LogUp - q11EdgeS005G017082F02LogDown) / q11EdgeS005G017082F02LogDown)) + ((q11EdgeS005G017082F02LogK : Rat) * L2.hi))) = N3.frac (2571562480808) 1099511627776 := root129_rup_cert (2571562480808 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G017082F02LogPositive.lo = N3.frac (1285781240397) (549755813888) := by simp only [q11EdgeS005G017082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G017082F02LogPositive.hi = N3.frac (321445310101) (137438953472) := by simp only [q11EdgeS005G017082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2571562480794 : Int) * 549755813888 = (1285781240397 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogP6) / ((1 : Rat) - (q11EdgeS005G017082F02LogY ^ 2))))) + ((q11EdgeS005G017082F02LogK : Rat) * L2.lo))) = q11EdgeS005G017082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2571562480808 : Int) * 137438953472 = (321445310101 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F02LogY * q11EdgeS005G017082F02LogP6) / ((1 : Rat) - (q11EdgeS005G017082F02LogY ^ 2))))) + ((q11EdgeS005G017082F02LogUp - q11EdgeS005G017082F02LogDown) / q11EdgeS005G017082F02LogDown)) + ((q11EdgeS005G017082F02LogK : Rat) * L2.hi))) = q11EdgeS005G017082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G017082F02LogValue : QI := ⟨((1285781240397 : Rat) / 549755813888), ((321445310101 : Rat) / 137438953472)⟩
theorem q11EdgeS005G017082F02LogValue_exact : logI q11EdgeS005G017082F02LogArgument = q11EdgeS005G017082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082F02LogArgument q11EdgeS005G017082F02LogK q11EdgeS005G017082F02LogPositive q11EdgeS005G017082F02LogValue q11EdgeS005G017082F02LogK_exact q11EdgeS005G017082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F02LogArgument = N3.frac (213933468070324026524919627917195460794208761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20631986582389615662979396202888244025000000 < (213933468070324026524919627917195460794208761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082F02LogPositive.lo = N3.frac (1285781240397) (549755813888) := by simp only [q11EdgeS005G017082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082F02LogPositive.hi = N3.frac (321445310101) (137438953472) := by simp only [q11EdgeS005G017082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082F02LogValue.lo = N3.frac (1285781240397) (549755813888) := by simp only [q11EdgeS005G017082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082F02LogValue.hi = N3.frac (321445310101) (137438953472) := by simp only [q11EdgeS005G017082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1285781240397 : Int) * 549755813888 = (1285781240397 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082F02LogPositive.lo = q11EdgeS005G017082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (321445310101 : Int) * 137438953472 = (321445310101 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082F02LogPositive.hi = q11EdgeS005G017082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082F02AtanMagnitude : Rat := ((13869116510110044448181 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082F02AtanReduced : Rat := ((4645543595675000000000 : Rat) / 13869116510110044448181)
def q11EdgeS005G017082F02AtanRatio : Rat := ((4713057872589955551819 : Rat) / 60122009636115177792724)
def q11EdgeS005G017082F02AtanDown : Rat := ((43096213555 : Rat) / 549755813888)
def q11EdgeS005G017082F02AtanUp : Rat := ((86192427111 : Rat) / 1099511627776)
def q11EdgeS005G017082F02AtanIndex : Nat := 1
theorem q11EdgeS005G017082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082F02AtanArgument = q11EdgeS005G017082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082F02AtanArgument = N3.frac (13869116510110044448181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4645543595675000000000 ≤ (13869116510110044448181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G017082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082F02AtanMagnitude = N3.frac (13869116510110044448181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13869116510110044448181 : Int) * 4645543595675000000000 = (13869116510110044448181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082F02AtanArgument = q11EdgeS005G017082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082F02AtanMagnitude = q11EdgeS005G017082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G017082F02AtanMagnitude = N3.frac (13869116510110044448181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4645543595675000000000 < (13869116510110044448181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G017082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (13869116510110044448181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13869116510110044448181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4645543595675000000000 * (13869116510110044448181 : Int) = (4645543595675000000000 : Int) * 1 * (13869116510110044448181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G017082F02AtanMagnitude) = N3.frac (4645543595675000000000) (13869116510110044448181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G017082F02AtanReduced = N3.frac (4645543595675000000000) (13869116510110044448181) := by simp only [q11EdgeS005G017082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (13869116510110044448181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (13869116510110044448181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4645543595675000000000 : Int) * 13869116510110044448181 = (4645543595675000000000 : Int) * 13869116510110044448181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G017082F02AtanMagnitude) = q11EdgeS005G017082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G017082F02AtanIndex_exact : atIdx q11EdgeS005G017082F02AtanReduced = q11EdgeS005G017082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G017082F02AtanReduced = N3.frac (4645543595675000000000) (13869116510110044448181) := by simp only [q11EdgeS005G017082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (13869116510110044448181 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 13869116510110044448181 ≤ (4645543595675000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (13869116510110044448181 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (4645543595675000000000 : Int) * 8 < (3 : Int) * 13869116510110044448181 := by decide +kernel
  have hBridge25 : q11EdgeS005G017082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G017082F02AtanIndex]
theorem q11EdgeS005G017082F02AtanRatio_exact : (q11EdgeS005G017082F02AtanReduced - (q11EdgeS005G017082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082F02AtanReduced * ((q11EdgeS005G017082F02AtanIndex : Rat) / 4)) = q11EdgeS005G017082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G017082F02AtanReduced = N3.frac (4645543595675000000000) (13869116510110044448181) := by simp only [q11EdgeS005G017082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G017082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G017082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G017082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13869116510110044448181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (55476466040440177792724 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4645543595675000000000 : Int) * 4 - (1 : Int) * 13869116510110044448181) * (55476466040440177792724 : Int) = (4713057872589955551819 : Int) * 13869116510110044448181 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082F02AtanReduced - ((q11EdgeS005G017082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (4713057872589955551819) (55476466040440177792724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13869116510110044448181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13869116510110044448181 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4645543595675000000000 : Int) * (1 : Int) * (13869116510110044448181 : Int) = (1161385898918750000000 : Int) * 13869116510110044448181 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082F02AtanReduced * ((q11EdgeS005G017082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1161385898918750000000) (13869116510110044448181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (13869116510110044448181 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13869116510110044448181 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 13869116510110044448181 + (1161385898918750000000 : Int) * 1) * (13869116510110044448181 : Int) = (15030502409028794448181 : Int) * 1 * 13869116510110044448181 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082F02AtanReduced * ((q11EdgeS005G017082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15030502409028794448181) (13869116510110044448181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (55476466040440177792724 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (13869116510110044448181 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60122009636115177792724 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15030502409028794448181 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4713057872589955551819 : Int) * 13869116510110044448181 * (60122009636115177792724 : Int) = (4713057872589955551819 : Int) * 55476466040440177792724 * (15030502409028794448181 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082F02AtanReduced - ((q11EdgeS005G017082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082F02AtanReduced * ((q11EdgeS005G017082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4713057872589955551819) (60122009636115177792724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082F02AtanRatio = N3.frac (4713057872589955551819) (60122009636115177792724) := by simp only [q11EdgeS005G017082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (60122009636115177792724 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (60122009636115177792724 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4713057872589955551819 : Int) * 60122009636115177792724 = (4713057872589955551819 : Int) * 60122009636115177792724 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082F02AtanReduced - ((q11EdgeS005G017082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082F02AtanReduced * ((q11EdgeS005G017082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082F02AtanDown_exact : rdn q11EdgeS005G017082F02AtanRatio = q11EdgeS005G017082F02AtanDown := by
  have hBridge1 : q11EdgeS005G017082F02AtanRatio = N3.frac (4713057872589955551819) (60122009636115177792724) := by simp only [q11EdgeS005G017082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (60122009636115177792724 : Nat) := by decide +kernel
  have hInt3 : (86192427110 : Int) * 60122009636115177792724 ≤ (4713057872589955551819 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4713057872589955551819 : Int) * 1099511627776 < ((86192427110 : Int)+1) * 60122009636115177792724 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082F02AtanRatio) = N3.frac (86192427110) 1099511627776 := root129_rdn_cert (86192427110 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (86192427110 : Int) * 549755813888 = (43096213555 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082F02AtanRatio) = q11EdgeS005G017082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082F02AtanUp_exact : rup q11EdgeS005G017082F02AtanRatio = q11EdgeS005G017082F02AtanUp := by
  have hBridge1 : q11EdgeS005G017082F02AtanRatio = N3.frac (4713057872589955551819) (60122009636115177792724) := by simp only [q11EdgeS005G017082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (60122009636115177792724 : Nat) := by decide +kernel
  have hInt3 : ((86192427111 : Int)-1) * 60122009636115177792724 < (4713057872589955551819 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4713057872589955551819 : Int) * 1099511627776 ≤ (86192427111 : Int) * 60122009636115177792724 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082F02AtanRatio) = N3.frac (86192427111) 1099511627776 := root129_rup_cert (86192427111 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082F02AtanUp = N3.frac (86192427111) (1099511627776) := by simp only [q11EdgeS005G017082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (86192427111 : Int) * 1099511627776 = (86192427111 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082F02AtanRatio) = q11EdgeS005G017082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082F02AtanH0 : Rat := ((1743991201754391337798617094655066202717331302443618428211637969501184453264990578564529769467396630991400806956035400457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS005G017082F02AtanH1 : Rat := ((1920319020937491342510542791275737733312583798547885437385322708259847656632106110134307657269791 : Rat) / (693 * 2 ^ 312))
def q11EdgeS005G017082F02AtanH2 : Rat := ((19048062772942641835936538032000957852368492512438714388605117989688508637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G017082F02AtanH3 : Rat := ((9000036325715619031538921133201119699566592657839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G017082F02AtanH4 : Rat := ((3307830451335226738799759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G017082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082F02AtanP1 : Rat := ((1857283622778165738025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G017082F02AtanP2 : Rat := ((3449502455439987845476292168935992930900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G017082F02AtanP3 : Rat := ((6406704417221758853338692052523765390150113440124217681058765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G017082F02AtanP4 : Rat := ((11899067190086505331474850266250834261236603772462902235264998514305942165973625390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G017082F02AtanP5 : Rat := ((22099942618484673517146648889270237936394661846165900347887966060313168832477432128198998088530582041015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G017082F02AtanP6 : Rat := ((41045861489648796739436884128847698976383404382554115254208418515514356022820945063471832067833975832532617220323484648681640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G017082F02AtanH6_exact : hsum (-q11EdgeS005G017082F02AtanDown ^ 2) 6 0 = q11EdgeS005G017082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge8 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (-1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082F02AtanH5_exact : hsum (-q11EdgeS005G017082F02AtanDown ^ 2) 5 1 = q11EdgeS005G017082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge8 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (-1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1857283622778165738025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH6)) = q11EdgeS005G017082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F02AtanDown ^ 2) 5 0 q11EdgeS005G017082F02AtanH6 q11EdgeS005G017082F02AtanH5 q11EdgeS005G017082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aa51f24c2c223921 : q11EdgeS005G017082F02AtanH4 = N3.frac (3307830451335226738799759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanH4_exact : hsum (-q11EdgeS005G017082F02AtanDown ^ 2) 4 2 = q11EdgeS005G017082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge8 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (-1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F02AtanH4 = N3.frac (3307830451335226738799759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa51f24c2c223921
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1857283622778165738025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1857283622778165738025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH5) = N3.frac (-1857283622778165738025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1857283622778165738025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307830451335226738799759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH5)) = N3.frac (3307830451335226738799759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307830451335226738799759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307830451335226738799759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH5)) = q11EdgeS005G017082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F02AtanDown ^ 2) 4 1 q11EdgeS005G017082F02AtanH5 q11EdgeS005G017082F02AtanH4 q11EdgeS005G017082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ef30b083c0e1c0aa : q11EdgeS005G017082F02AtanH3 = N3.frac (9000036325715619031538921133201119699566592657839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanH3_exact : hsum (-q11EdgeS005G017082F02AtanDown ^ 2) 3 3 = q11EdgeS005G017082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge8 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (-1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F02AtanH3 = N3.frac (9000036325715619031538921133201119699566592657839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ef30b083c0e1c0aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F02AtanH4 = N3.frac (3307830451335226738799759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa51f24c2c223921
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1857283622778165738025 : Int) * (3307830451335226738799759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6143579324191824978054109890125926364927135975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH4) = N3.frac (-6143579324191824978054109890125926364927135975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6143579324191824978054109890125926364927135975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9000036325715619031538921133201119699566592657839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH4)) = N3.frac (9000036325715619031538921133201119699566592657839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9000036325715619031538921133201119699566592657839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9000036325715619031538921133201119699566592657839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH4)) = q11EdgeS005G017082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F02AtanDown ^ 2) 3 2 q11EdgeS005G017082F02AtanH4 q11EdgeS005G017082F02AtanH3 q11EdgeS005G017082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_38c44da8d2c0b2de : q11EdgeS005G017082F02AtanH2 = N3.frac (19048062772942641835936538032000957852368492512438714388605117989688508637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanH2_exact : hsum (-q11EdgeS005G017082F02AtanDown ^ 2) 2 4 = q11EdgeS005G017082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge8 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (-1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F02AtanH2 = N3.frac (19048062772942641835936538032000957852368492512438714388605117989688508637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_38c44da8d2c0b2de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F02AtanH3 = N3.frac (9000036325715619031538921133201119699566592657839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ef30b083c0e1c0aa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1857283622778165738025 : Int) * (9000036325715619031538921133201119699566592657839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16715620072160196566521043646191340365196311683519428461079831736627975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH3) = N3.frac (-16715620072160196566521043646191340365196311683519428461079831736627975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16715620072160196566521043646191340365196311683519428461079831736627975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19048062772942641835936538032000957852368492512438714388605117989688508637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH3)) = N3.frac (19048062772942641835936538032000957852368492512438714388605117989688508637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19048062772942641835936538032000957852368492512438714388605117989688508637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19048062772942641835936538032000957852368492512438714388605117989688508637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH3)) = q11EdgeS005G017082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F02AtanDown ^ 2) 2 3 q11EdgeS005G017082F02AtanH3 q11EdgeS005G017082F02AtanH2 q11EdgeS005G017082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a2a9e70fd191fa08 : q11EdgeS005G017082F02AtanH1 = N3.frac (1920319020937491342510542791275737733312583798547885437385322708259847656632106110134307657269791) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanH1_exact : hsum (-q11EdgeS005G017082F02AtanDown ^ 2) 1 5 = q11EdgeS005G017082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge8 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (-1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F02AtanH1 = N3.frac (1920319020937491342510542791275737733312583798547885437385322708259847656632106110134307657269791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a2a9e70fd191fa08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F02AtanH2 = N3.frac (19048062772942641835936538032000957852368492512438714388605117989688508637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_38c44da8d2c0b2de
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1857283622778165738025 : Int) * (19048062772942641835936538032000957852368492512438714388605117989688508637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-7075531006767364650590076400694057598450360297375460496578117548483424052768761175474538364385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH2) = N3.frac (-7075531006767364650590076400694057598450360297375460496578117548483424052768761175474538364385) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-7075531006767364650590076400694057598450360297375460496578117548483424052768761175474538364385 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1920319020937491342510542791275737733312583798547885437385322708259847656632106110134307657269791 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH2)) = N3.frac (1920319020937491342510542791275737733312583798547885437385322708259847656632106110134307657269791) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1920319020937491342510542791275737733312583798547885437385322708259847656632106110134307657269791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1920319020937491342510542791275737733312583798547885437385322708259847656632106110134307657269791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH2)) = q11EdgeS005G017082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F02AtanDown ^ 2) 1 4 q11EdgeS005G017082F02AtanH2 q11EdgeS005G017082F02AtanH1 q11EdgeS005G017082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7de1ee5d4d69279e : q11EdgeS005G017082F02AtanH0 = N3.frac (1743991201754391337798617094655066202717331302443618428211637969501184453264990578564529769467396630991400806956035400457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanH0_exact : hsum (-q11EdgeS005G017082F02AtanDown ^ 2) 0 6 = q11EdgeS005G017082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge8 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (-1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F02AtanH0 = N3.frac (1743991201754391337798617094655066202717331302443618428211637969501184453264990578564529769467396630991400806956035400457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7de1ee5d4d69279e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F02AtanH1 = N3.frac (1920319020937491342510542791275737733312583798547885437385322708259847656632106110134307657269791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a2a9e70fd191fa08
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1857283622778165738025 : Int) * (1920319020937491342510542791275737733312583798547885437385322708259847656632106110134307657269791 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-3566577068096604224382891866503356765565293680065062405204739563921798744453706472915767469259147509654757670052502775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH1) = N3.frac (-3566577068096604224382891866503356765565293680065062405204739563921798744453706472915767469259147509654757670052502775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-3566577068096604224382891866503356765565293680065062405204739563921798744453706472915767469259147509654757670052502775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1743991201754391337798617094655066202717331302443618428211637969501184453264990578564529769467396630991400806956035400457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH1)) = N3.frac (1743991201754391337798617094655066202717331302443618428211637969501184453264990578564529769467396630991400806956035400457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1743991201754391337798617094655066202717331302443618428211637969501184453264990578564529769467396630991400806956035400457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1743991201754391337798617094655066202717331302443618428211637969501184453264990578564529769467396630991400806956035400457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082F02AtanDown ^ 2)) * q11EdgeS005G017082F02AtanH1)) = q11EdgeS005G017082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F02AtanDown ^ 2) 0 5 q11EdgeS005G017082F02AtanH1 q11EdgeS005G017082F02AtanH0 q11EdgeS005G017082F02AtanH1_exact hBridge33
theorem q11EdgeS005G017082F02AtanP0_exact : (q11EdgeS005G017082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G017082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d20b60ed7a7f4591 : q11EdgeS005G017082F02AtanP1 = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanP1_exact : (q11EdgeS005G017082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G017082F02AtanP1 = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d20b60ed7a7f4591
  have hBridge2 : q11EdgeS005G017082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge10 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1857283622778165738025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F02AtanP0 * (q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1857283622778165738025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1857283622778165738025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F02AtanP0 * (q11EdgeS005G017082F02AtanDown ^ 2)) = q11EdgeS005G017082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F02AtanDown ^ 2) 0 q11EdgeS005G017082F02AtanP0 q11EdgeS005G017082F02AtanP1 q11EdgeS005G017082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dc99af56d3ee515d : q11EdgeS005G017082F02AtanP2 = N3.frac (3449502455439987845476292168935992930900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanP2_exact : (q11EdgeS005G017082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G017082F02AtanP2 = N3.frac (3449502455439987845476292168935992930900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc99af56d3ee515d
  have hBridge2 : q11EdgeS005G017082F02AtanP1 = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d20b60ed7a7f4591
  have hBridge3 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge10 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1857283622778165738025 : Int) * (1857283622778165738025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3449502455439987845476292168935992930900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F02AtanP1 * (q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (3449502455439987845476292168935992930900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3449502455439987845476292168935992930900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3449502455439987845476292168935992930900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F02AtanP1 * (q11EdgeS005G017082F02AtanDown ^ 2)) = q11EdgeS005G017082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F02AtanDown ^ 2) 1 q11EdgeS005G017082F02AtanP1 q11EdgeS005G017082F02AtanP2 q11EdgeS005G017082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f6f06027a3f44c1e : q11EdgeS005G017082F02AtanP3 = N3.frac (6406704417221758853338692052523765390150113440124217681058765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanP3_exact : (q11EdgeS005G017082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G017082F02AtanP3 = N3.frac (6406704417221758853338692052523765390150113440124217681058765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f6f06027a3f44c1e
  have hBridge2 : q11EdgeS005G017082F02AtanP2 = N3.frac (3449502455439987845476292168935992930900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc99af56d3ee515d
  have hBridge3 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge10 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3449502455439987845476292168935992930900625 : Int) * (1857283622778165738025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6406704417221758853338692052523765390150113440124217681058765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F02AtanP2 * (q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (6406704417221758853338692052523765390150113440124217681058765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6406704417221758853338692052523765390150113440124217681058765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6406704417221758853338692052523765390150113440124217681058765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F02AtanP2 * (q11EdgeS005G017082F02AtanDown ^ 2)) = q11EdgeS005G017082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F02AtanDown ^ 2) 2 q11EdgeS005G017082F02AtanP2 q11EdgeS005G017082F02AtanP3 q11EdgeS005G017082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3e17bf8e44ed6871 : q11EdgeS005G017082F02AtanP4 = N3.frac (11899067190086505331474850266250834261236603772462902235264998514305942165973625390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanP4_exact : (q11EdgeS005G017082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G017082F02AtanP4 = N3.frac (11899067190086505331474850266250834261236603772462902235264998514305942165973625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3e17bf8e44ed6871
  have hBridge2 : q11EdgeS005G017082F02AtanP3 = N3.frac (6406704417221758853338692052523765390150113440124217681058765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f6f06027a3f44c1e
  have hBridge3 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge10 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6406704417221758853338692052523765390150113440124217681058765625 : Int) * (1857283622778165738025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11899067190086505331474850266250834261236603772462902235264998514305942165973625390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F02AtanP3 * (q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (11899067190086505331474850266250834261236603772462902235264998514305942165973625390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11899067190086505331474850266250834261236603772462902235264998514305942165973625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11899067190086505331474850266250834261236603772462902235264998514305942165973625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F02AtanP3 * (q11EdgeS005G017082F02AtanDown ^ 2)) = q11EdgeS005G017082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F02AtanDown ^ 2) 3 q11EdgeS005G017082F02AtanP3 q11EdgeS005G017082F02AtanP4 q11EdgeS005G017082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5a3e01d5bc1b02e2 : q11EdgeS005G017082F02AtanP5 = N3.frac (22099942618484673517146648889270237936394661846165900347887966060313168832477432128198998088530582041015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanP5_exact : (q11EdgeS005G017082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G017082F02AtanP5 = N3.frac (22099942618484673517146648889270237936394661846165900347887966060313168832477432128198998088530582041015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5a3e01d5bc1b02e2
  have hBridge2 : q11EdgeS005G017082F02AtanP4 = N3.frac (11899067190086505331474850266250834261236603772462902235264998514305942165973625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3e17bf8e44ed6871
  have hBridge3 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge10 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11899067190086505331474850266250834261236603772462902235264998514305942165973625390625 : Int) * (1857283622778165738025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (22099942618484673517146648889270237936394661846165900347887966060313168832477432128198998088530582041015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F02AtanP4 * (q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (22099942618484673517146648889270237936394661846165900347887966060313168832477432128198998088530582041015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22099942618484673517146648889270237936394661846165900347887966060313168832477432128198998088530582041015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (22099942618484673517146648889270237936394661846165900347887966060313168832477432128198998088530582041015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F02AtanP4 * (q11EdgeS005G017082F02AtanDown ^ 2)) = q11EdgeS005G017082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F02AtanDown ^ 2) 4 q11EdgeS005G017082F02AtanP4 q11EdgeS005G017082F02AtanP5 q11EdgeS005G017082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_da19f8357bf3777a : q11EdgeS005G017082F02AtanP6 = N3.frac (41045861489648796739436884128847698976383404382554115254208418515514356022820945063471832067833975832532617220323484648681640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanP6_exact : (q11EdgeS005G017082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G017082F02AtanP6 = N3.frac (41045861489648796739436884128847698976383404382554115254208418515514356022820945063471832067833975832532617220323484648681640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_da19f8357bf3777a
  have hBridge2 : q11EdgeS005G017082F02AtanP5 = N3.frac (22099942618484673517146648889270237936394661846165900347887966060313168832477432128198998088530582041015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5a3e01d5bc1b02e2
  have hBridge3 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43096213555 : Int) * (43096213555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1857283622778165738025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F02AtanDown ^ 2) = (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanDown) := pow_two q11EdgeS005G017082F02AtanDown
  have hBridge10 : (q11EdgeS005G017082F02AtanDown ^ 2) = N3.frac (1857283622778165738025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22099942618484673517146648889270237936394661846165900347887966060313168832477432128198998088530582041015625 : Int) * (1857283622778165738025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (41045861489648796739436884128847698976383404382554115254208418515514356022820945063471832067833975832532617220323484648681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F02AtanP5 * (q11EdgeS005G017082F02AtanDown ^ 2)) = N3.frac (41045861489648796739436884128847698976383404382554115254208418515514356022820945063471832067833975832532617220323484648681640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41045861489648796739436884128847698976383404382554115254208418515514356022820945063471832067833975832532617220323484648681640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (41045861489648796739436884128847698976383404382554115254208418515514356022820945063471832067833975832532617220323484648681640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F02AtanP5 * (q11EdgeS005G017082F02AtanDown ^ 2)) = q11EdgeS005G017082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F02AtanDown ^ 2) 5 q11EdgeS005G017082F02AtanP5 q11EdgeS005G017082F02AtanP6 q11EdgeS005G017082F02AtanP5_exact hBridge19
def q11EdgeS005G017082F02AtanSeries : QI := ⟨((295302020401375051159472886326254946420621792860802805336969758252496882915676426048879799001237881468638127693541193632441879458296312767020315501100029345 : Rat) / (9009 * 2 ^ 507)), ((295302020404810587929414351392437949202530298633911010461371664313140672551486446583713360429171431004364924446730535929280672312194646891404397266520484447 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS005G017082F02AtanShifted : QI := ⟨((581754268018233797457204139614697935907947278905473323091231014820291414762590286781549897817552649912344593080875069230376775521952087563430930208654086913807314607595797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((581754268019871989051085221633901268027549198663154446996201067767336309044003600337381400344368463015234751781913880131109059789877570516689885001182838653090143795224299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G017082F02AtanPositive : QI := ⟨((2245561769389856640096005675322324129546844455381270181652209860781567152160183613115817567880715442195541227954152171432639623737921757535935087164175430895675105195516181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2245561769391494831698886383802262429350451754160777428836696432342138038472985773087413862085939981209363814713590662067189149869038521214206871016830489246901732205731563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G017082F02AtanValue : QI := ⟨((85733463741 : Rat) / 68719476736), ((685867709929 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a6c314be2e8edd4a : q11EdgeS005G017082F02AtanSeries.lo = N3.frac (295302020401375051159472886326254946420621792860802805336969758252496882915676426048879799001237881468638127693541193632441879458296312767020315501100029345) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2acd071cd126202 : q11EdgeS005G017082F02AtanSeries.hi = N3.frac (295302020404810587929414351392437949202530298633911010461371664313140672551486446583713360429171431004364924446730535929280672312194646891404397266520484447) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanSeries_exact : atser q11EdgeS005G017082F02AtanRatio = q11EdgeS005G017082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082F02AtanRatio q11EdgeS005G017082F02AtanDown q11EdgeS005G017082F02AtanUp q11EdgeS005G017082F02AtanH0 q11EdgeS005G017082F02AtanP6 q11EdgeS005G017082F02AtanSeries
    q11EdgeS005G017082F02AtanDown_exact q11EdgeS005G017082F02AtanUp_exact q11EdgeS005G017082F02AtanH0_exact q11EdgeS005G017082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F02AtanDown = N3.frac (43096213555) (549755813888) := by simp only [q11EdgeS005G017082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082F02AtanUp = N3.frac (86192427111) (1099511627776) := by simp only [q11EdgeS005G017082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082F02AtanH0 = N3.frac (1743991201754391337798617094655066202717331302443618428211637969501184453264990578564529769467396630991400806956035400457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7de1ee5d4d69279e
  have hBridge7 : q11EdgeS005G017082F02AtanP6 = N3.frac (41045861489648796739436884128847698976383404382554115254208418515514356022820945063471832067833975832532617220323484648681640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_da19f8357bf3777a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (43096213555 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G017082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (43096213555 : Int) * (1743991201754391337798617094655066202717331302443618428211637969501184453264990578564529769467396630991400806956035400457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (75159417268848339752811345894928382134969031109796473129142186669969622023353950978879980293121843819092940545176631114234816594635 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanH0) = N3.frac (75159417268848339752811345894928382134969031109796473129142186669969622023353950978879980293121843819092940545176631114234816594635) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43096213555 : Int) * (41045861489648796739436884128847698976383404382554115254208418515514356022820945063471832067833975832532617220323484648681640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1768921212306854966231559648860610571156574096828475067339449116823422767827791901982305104522470268763534588230131380601348133582763671875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanP6) = N3.frac (1768921212306854966231559648860610571156574096828475067339449116823422767827791901982305104522470268763534588230131380601348133582763671875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1768921212306854966231559648860610571156574096828475067339449116823422767827791901982305104522470268763534588230131380601348133582763671875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1768921212306854966231559648860610571156574096828475067339449116823422767827791901982305104522470268763534588230131380601348133582763671875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanP6) / (13 : Rat)) = N3.frac (1768921212306854966231559648860610571156574096828475067339449116823422767827791901982305104522470268763534588230131380601348133582763671875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((75159417268848339752811345894928382134969031109796473129142186669969622023353950978879980293121843819092940545176631114234816594635 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1768921212306854966231559648860610571156574096828475067339449116823422767827791901982305104522470268763534588230131380601348133582763671875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (295302020401375051159472886326254946420621792860802805336969758252496882915676426048879799001237881468638127693541193632441879458296312767020315501100029345 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanH0) - ((q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanP6) / (13 : Rat))) = N3.frac (295302020401375051159472886326254946420621792860802805336969758252496882915676426048879799001237881468638127693541193632441879458296312767020315501100029345) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((75159417268848339752811345894928382134969031109796473129142186669969622023353950978879980293121843819092940545176631114234816594635 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1768921212306854966231559648860610571156574096828475067339449116823422767827791901982305104522470268763534588230131380601348133582763671875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (295302020401377502884273143627238143362295113667054428348667962518940215392152343312836008320814028943512995837333699891381166420389826235533461211549248095 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanH0) + ((q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanP6) / (13 : Rat))) = N3.frac (295302020401377502884273143627238143362295113667054428348667962518940215392152343312836008320814028943512995837333699891381166420389826235533461211549248095) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((86192427111 : Int) * 549755813888 - (43096213555 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G017082F02AtanUp - q11EdgeS005G017082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((295302020401377502884273143627238143362295113667054428348667962518940215392152343312836008320814028943512995837333699891381166420389826235533461211549248095 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (295302020404810587929414351392437949202530298633911010461371664313140672551486446583713360429171431004364924446730535929280672312194646891404397266520484447 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanH0) + ((q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G017082F02AtanUp - q11EdgeS005G017082F02AtanDown)) = N3.frac (295302020404810587929414351392437949202530298633911010461371664313140672551486446583713360429171431004364924446730535929280672312194646891404397266520484447) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G017082F02AtanSeries.lo = N3.frac (295302020401375051159472886326254946420621792860802805336969758252496882915676426048879799001237881468638127693541193632441879458296312767020315501100029345) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6c314be2e8edd4a
  have hBridge52 : q11EdgeS005G017082F02AtanSeries.hi = N3.frac (295302020404810587929414351392437949202530298633911010461371664313140672551486446583713360429171431004364924446730535929280672312194646891404397266520484447) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2acd071cd126202
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (295302020401375051159472886326254946420621792860802805336969758252496882915676426048879799001237881468638127693541193632441879458296312767020315501100029345 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (295302020401375051159472886326254946420621792860802805336969758252496882915676426048879799001237881468638127693541193632441879458296312767020315501100029345 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanH0) - ((q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanP6) / (13 : Rat))) = q11EdgeS005G017082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (295302020404810587929414351392437949202530298633911010461371664313140672551486446583713360429171431004364924446730535929280672312194646891404397266520484447 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (295302020404810587929414351392437949202530298633911010461371664313140672551486446583713360429171431004364924446730535929280672312194646891404397266520484447 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanH0) + ((q11EdgeS005G017082F02AtanDown * q11EdgeS005G017082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G017082F02AtanUp - q11EdgeS005G017082F02AtanDown)) = q11EdgeS005G017082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a4cae7cb3757433a : q11EdgeS005G017082F02AtanShifted.lo = N3.frac (581754268018233797457204139614697935907947278905473323091231014820291414762590286781549897817552649912344593080875069230376775521952087563430930208654086913807314607595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e10daa755ef5715 : q11EdgeS005G017082F02AtanShifted.hi = N3.frac (581754268019871989051085221633901268027549198663154446996201067767336309044003600337381400344368463015234751781913880131109059789877570516689885001182838653090143795224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanShifted_exact : atanS q11EdgeS005G017082F02AtanReduced = q11EdgeS005G017082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082F02AtanReduced q11EdgeS005G017082F02AtanRatio q11EdgeS005G017082F02AtanIndex q11EdgeS005G017082F02AtanSeries q11EdgeS005G017082F02AtanShifted
    q11EdgeS005G017082F02AtanIndex_exact q11EdgeS005G017082F02AtanRatio_exact q11EdgeS005G017082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082F02AtanSeries.lo = N3.frac (295302020401375051159472886326254946420621792860802805336969758252496882915676426048879799001237881468638127693541193632441879458296312767020315501100029345) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6c314be2e8edd4a
  have hBridge9 : q11EdgeS005G017082F02AtanSeries.hi = N3.frac (295302020404810587929414351392437949202530298633911010461371664313140672551486446583713360429171431004364924446730535929280672312194646891404397266520484447) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2acd071cd126202
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (295302020401375051159472886326254946420621792860802805336969758252496882915676426048879799001237881468638127693541193632441879458296312767020315501100029345 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (581754268018233797457204139614697935907947278905473323091231014820291414762590286781549897817552649912344593080875069230376775521952087563430930208654086913807314607595797 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G017082F02AtanSeries.lo) = N3.frac (581754268018233797457204139614697935907947278905473323091231014820291414762590286781549897817552649912344593080875069230376775521952087563430930208654086913807314607595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (295302020404810587929414351392437949202530298633911010461371664313140672551486446583713360429171431004364924446730535929280672312194646891404397266520484447 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (581754268019871989051085221633901268027549198663154446996201067767336309044003600337381400344368463015234751781913880131109059789877570516689885001182838653090143795224299 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G017082F02AtanSeries.hi) = N3.frac (581754268019871989051085221633901268027549198663154446996201067767336309044003600337381400344368463015234751781913880131109059789877570516689885001182838653090143795224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082F02AtanShifted.lo = N3.frac (581754268018233797457204139614697935907947278905473323091231014820291414762590286781549897817552649912344593080875069230376775521952087563430930208654086913807314607595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4cae7cb3757433a
  have hBridge21 : q11EdgeS005G017082F02AtanShifted.hi = N3.frac (581754268019871989051085221633901268027549198663154446996201067767336309044003600337381400344368463015234751781913880131109059789877570516689885001182838653090143795224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e10daa755ef5715
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (581754268018233797457204139614697935907947278905473323091231014820291414762590286781549897817552649912344593080875069230376775521952087563430930208654086913807314607595797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (581754268018233797457204139614697935907947278905473323091231014820291414762590286781549897817552649912344593080875069230376775521952087563430930208654086913807314607595797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G017082F02AtanSeries.lo) = q11EdgeS005G017082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (581754268019871989051085221633901268027549198663154446996201067767336309044003600337381400344368463015234751781913880131109059789877570516689885001182838653090143795224299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (581754268019871989051085221633901268027549198663154446996201067767336309044003600337381400344368463015234751781913880131109059789877570516689885001182838653090143795224299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G017082F02AtanSeries.hi) = q11EdgeS005G017082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6cacfedd7f71f671 : q11EdgeS005G017082F02AtanPositive.lo = N3.frac (2245561769389856640096005675322324129546844455381270181652209860781567152160183613115817567880715442195541227954152171432639623737921757535935087164175430895675105195516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64a1b7662f0c2768 : q11EdgeS005G017082F02AtanPositive.hi = N3.frac (2245561769391494831698886383802262429350451754160777428836696432342138038472985773087413862085939981209363814713590662067189149869038521214206871016830489246901732205731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F02AtanPositive_exact : atanP q11EdgeS005G017082F02AtanMagnitude = q11EdgeS005G017082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082F02AtanMagnitude q11EdgeS005G017082F02AtanReduced q11EdgeS005G017082F02AtanShifted q11EdgeS005G017082F02AtanPositive
    q11EdgeS005G017082F02AtanReduced_exact q11EdgeS005G017082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F02AtanMagnitude = N3.frac (13869116510110044448181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4645543595675000000000 < (13869116510110044448181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G017082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G017082F02AtanShifted.lo = N3.frac (581754268018233797457204139614697935907947278905473323091231014820291414762590286781549897817552649912344593080875069230376775521952087563430930208654086913807314607595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4cae7cb3757433a
  have hBridge24 : q11EdgeS005G017082F02AtanShifted.hi = N3.frac (581754268019871989051085221633901268027549198663154446996201067767336309044003600337381400344368463015234751781913880131109059789877570516689885001182838653090143795224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e10daa755ef5715
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (581754268019871989051085221633901268027549198663154446996201067767336309044003600337381400344368463015234751781913880131109059789877570516689885001182838653090143795224299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2245561769389856640096005675322324129546844455381270181652209860781567152160183613115817567880715442195541227954152171432639623737921757535935087164175430895675105195516181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082F02AtanShifted.hi) = N3.frac (2245561769389856640096005675322324129546844455381270181652209860781567152160183613115817567880715442195541227954152171432639623737921757535935087164175430895675105195516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (581754268018233797457204139614697935907947278905473323091231014820291414762590286781549897817552649912344593080875069230376775521952087563430930208654086913807314607595797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2245561769391494831698886383802262429350451754160777428836696432342138038472985773087413862085939981209363814713590662067189149869038521214206871016830489246901732205731563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082F02AtanShifted.lo) = N3.frac (2245561769391494831698886383802262429350451754160777428836696432342138038472985773087413862085939981209363814713590662067189149869038521214206871016830489246901732205731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G017082F02AtanPositive.lo = N3.frac (2245561769389856640096005675322324129546844455381270181652209860781567152160183613115817567880715442195541227954152171432639623737921757535935087164175430895675105195516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cacfedd7f71f671
  have hBridge46 : q11EdgeS005G017082F02AtanPositive.hi = N3.frac (2245561769391494831698886383802262429350451754160777428836696432342138038472985773087413862085939981209363814713590662067189149869038521214206871016830489246901732205731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64a1b7662f0c2768
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2245561769389856640096005675322324129546844455381270181652209860781567152160183613115817567880715442195541227954152171432639623737921757535935087164175430895675105195516181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2245561769389856640096005675322324129546844455381270181652209860781567152160183613115817567880715442195541227954152171432639623737921757535935087164175430895675105195516181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082F02AtanShifted.hi) = q11EdgeS005G017082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2245561769391494831698886383802262429350451754160777428836696432342138038472985773087413862085939981209363814713590662067189149869038521214206871016830489246901732205731563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2245561769391494831698886383802262429350451754160777428836696432342138038472985773087413862085939981209363814713590662067189149869038521214206871016830489246901732205731563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082F02AtanShifted.lo) = q11EdgeS005G017082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G017082F02AtanValue_exact : atanI q11EdgeS005G017082F02AtanArgument = q11EdgeS005G017082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082F02AtanArgument q11EdgeS005G017082F02AtanMagnitude q11EdgeS005G017082F02AtanPositive q11EdgeS005G017082F02AtanValue
    q11EdgeS005G017082F02AtanMagnitude_exact q11EdgeS005G017082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F02AtanArgument = N3.frac (13869116510110044448181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4645543595675000000000 ≤ (13869116510110044448181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G017082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082F02AtanPositive.lo = N3.frac (2245561769389856640096005675322324129546844455381270181652209860781567152160183613115817567880715442195541227954152171432639623737921757535935087164175430895675105195516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cacfedd7f71f671
  have hBridge10 : q11EdgeS005G017082F02AtanPositive.hi = N3.frac (2245561769391494831698886383802262429350451754160777428836696432342138038472985773087413862085939981209363814713590662067189149869038521214206871016830489246901732205731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64a1b7662f0c2768
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1371735419856 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2245561769389856640096005675322324129546844455381270181652209860781567152160183613115817567880715442195541227954152171432639623737921757535935087164175430895675105195516181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 706365823299283335968396218251783378037444181654559350575792983022445670629544646702897023133453081869492837139968276735107502599908413876484409512080551962030907857043456 rfl
  have hInt13 : (2245561769389856640096005675322324129546844455381270181652209860781567152160183613115817567880715442195541227954152171432639623737921757535935087164175430895675105195516181 : Int) * 1099511627776 < ((1371735419856 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1093559468847710200832679586113441277865859541050639055701976300130512665052200535483588588546482864893955535498287868267458309425352908512275155005295448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS005G017082F02AtanPositive.lo) = N3.frac (1371735419856) 1099511627776 := root129_rdn_cert (1371735419856 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1371735419858 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2245561769391494831698886383802262429350451754160777428836696432342138038472985773087413862085939981209363814713590662067189149869038521214206871016830489246901732205731563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 707651247044632150692407070996720919864531921952984215674827489493628953166390831232240506120807267051244233843792752646182127192369317851720592192155942237953751030693887 rfl
  have hInt17 : (2245561769391494831698886383802262429350451754160777428836696432342138038472985773087413862085939981209363814713590662067189149869038521214206871016830489246901732205731563 : Int) * 1099511627776 ≤ (1371735419858 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1092274045102361386108668733368503736038771800752214190602941793659329382515354350954245105559128679712204138794463392356383684832892004537038972325220057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS005G017082F02AtanPositive.hi) = N3.frac (1371735419858) 1099511627776 := root129_rup_cert (1371735419858 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G017082F02AtanValue.lo = N3.frac (85733463741) (68719476736) := by simp only [q11EdgeS005G017082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G017082F02AtanValue.hi = N3.frac (685867709929) (549755813888) := by simp only [q11EdgeS005G017082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1371735419856 : Int) * 68719476736 = (85733463741 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G017082F02AtanPositive.lo) = q11EdgeS005G017082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1371735419858 : Int) * 549755813888 = (685867709929 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G017082F02AtanPositive.hi) = q11EdgeS005G017082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G017082F02 : EV := ⟨⟨((1971679713011 : Rat) / 1099511627776), ((492919928259 : Rat) / 274877906944)⟩, ⟨((1285781240397 : Rat) / 1099511627776), ((321445310101 : Rat) / 274877906944)⟩, ⟨((85733463741 : Rat) / 68719476736), ((685867709929 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G017082F02AtU_exact : edge q11EdgeS005G017082F02U q11EdgeS005G017082Y = q11EdgeS005G017082F02 := by
  refine q11Edge082_exact q11EdgeS005G017082F02U q11EdgeS005G017082Y q11EdgeS005G017082F02LogArgument q11EdgeS005G017082F02AtanArgument q11EdgeS005G017082F02LogValue q11EdgeS005G017082F02AtanValue q11EdgeS005G017082F02
    q11EdgeS005G017082F02LogArgument_exact q11EdgeS005G017082F02AtanArgument_exact q11EdgeS005G017082F02LogValue_exact q11EdgeS005G017082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F02U = N3.frac (13869116510110044448181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 4542244663422437845000 ≤ (13869116510110044448181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G017082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082F02LogValue.lo = N3.frac (1285781240397) (549755813888) := by simp only [q11EdgeS005G017082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082F02LogValue.hi = N3.frac (321445310101) (137438953472) := by simp only [q11EdgeS005G017082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1285781240397 : Int) * (1099511627776 : Int) = (1285781240397 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.lo) = N3.frac (1285781240397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (321445310101 : Int) * (274877906944 : Int) = (321445310101 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.hi) = N3.frac (321445310101) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082F02AtanValue.lo = N3.frac (85733463741) (68719476736) := by simp only [q11EdgeS005G017082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082F02AtanValue.hi = N3.frac (685867709929) (549755813888) := by simp only [q11EdgeS005G017082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1285781240397 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (186269612621 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.lo) - (1 : Rat)) = N3.frac (186269612621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (13869116510110044448181 : Int) * (186269612621 : Int) * (4994250823636453882078135582720000 : Int) = (2583394959733713409443766578092401 : Int) * 4542244663422437845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.lo) - (1 : Rat))) = N3.frac (2583394959733713409443766578092401) (4994250823636453882078135582720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (975439613991494898843385856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (85733463741 : Int) * (975439613991494898843385856 : Int) = (1244620448178241802875546875 : Int) * 908448932684487569 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082F02AtanValue.lo) = N3.frac (1244620448178241802875546875) (975439613991494898843385856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (975439613991494898843385856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2583394959733713409443766578092401 : Int) * 975439613991494898843385856 + (1244620448178241802875546875 : Int) * 4994250823636453882078135582720000) * (4994250823636453882078135582720000 : Int) = (8955851654406311440166566578092401 : Int) * 4994250823636453882078135582720000 * 975439613991494898843385856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F02AtanValue.lo)) = N3.frac (8955851654406311440166566578092401) (4994250823636453882078135582720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((321445310101 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (46567403157 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.hi) - (1 : Rat)) = N3.frac (46567403157) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1248562705909113470519533895680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (13869116510110044448181 : Int) * (46567403157 : Int) * (1248562705909113470519533895680000 : Int) = (645848739957699306253634222307417 : Int) * 4542244663422437845000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.hi) - (1 : Rat))) = N3.frac (645848739957699306253634222307417) (1248562705909113470519533895680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (685867709929 : Int) * (7803516911931959190747086848 : Int) = (9956963585440451746740859375 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082F02AtanValue.hi) = N3.frac (9956963585440451746740859375) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1248562705909113470519533895680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1248562705909113470519533895680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((645848739957699306253634222307417 : Int) * 7803516911931959190747086848 + (9956963585440451746740859375 : Int) * 1248562705909113470519533895680000) * (1248562705909113470519533895680000 : Int) = (2238962913628171585732171722307417 : Int) * 1248562705909113470519533895680000 * 7803516911931959190747086848 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F02AtanValue.hi)) = N3.frac (2238962913628171585732171722307417) (1248562705909113470519533895680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4994250823636453882078135582720000 : Nat) := by decide +kernel
  have hInt79 : (1971679713011 : Int) * 4994250823636453882078135582720000 ≤ (8955851654406311440166566578092401 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8955851654406311440166566578092401 : Int) * 1099511627776 < ((1971679713011 : Int)+1) * 4994250823636453882078135582720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F02AtanValue.lo))) = N3.frac (1971679713011) 1099511627776 := root129_rdn_cert (1971679713011 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1248562705909113470519533895680000 : Nat) := by decide +kernel
  have hInt83 : ((1971679713036 : Int)-1) * 1248562705909113470519533895680000 < (2238962913628171585732171722307417 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2238962913628171585732171722307417 : Int) * 1099511627776 ≤ (1971679713036 : Int) * 1248562705909113470519533895680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F02AtanValue.hi))) = N3.frac (1971679713036) 1099511627776 := root129_rup_cert (1971679713036 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082F02.g.lo = N3.frac (1971679713011) (1099511627776) := by simp only [q11EdgeS005G017082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1971679713011 : Int) * 1099511627776 = (1971679713011 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F02AtanValue.lo))) = q11EdgeS005G017082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082F02.g.hi = N3.frac (492919928259) (274877906944) := by simp only [q11EdgeS005G017082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1971679713036 : Int) * 274877906944 = (492919928259 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F02AtanValue.hi))) = q11EdgeS005G017082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082F02.l.lo = N3.frac (1285781240397) (1099511627776) := by simp only [q11EdgeS005G017082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1285781240397 : Int) * 1099511627776 = (1285781240397 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.lo) = q11EdgeS005G017082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082F02.l.hi = N3.frac (321445310101) (274877906944) := by simp only [q11EdgeS005G017082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (321445310101 : Int) * 274877906944 = (321445310101 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F02LogValue.hi) = q11EdgeS005G017082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082F02.a.lo = N3.frac (85733463741) (68719476736) := by simp only [q11EdgeS005G017082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (85733463741 : Int) * 68719476736 = (85733463741 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082F02AtanValue.lo = q11EdgeS005G017082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082F02.a.hi = N3.frac (685867709929) (549755813888) := by simp only [q11EdgeS005G017082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (685867709929 : Int) * 549755813888 = (685867709929 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082F02AtanValue.hi = q11EdgeS005G017082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082F02_exact : edge (q11EdgeS005G017082X + frequencyEdge 2) q11EdgeS005G017082Y = q11EdgeS005G017082F02 := by
  rw [q11EdgeS005G017082F02U_exact]
  exact q11EdgeS005G017082F02AtU_exact

end Li2Lean.P0.Q11Data
end
