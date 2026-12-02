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

def q11EdgeS005G017082P04U : Rat := ((-893178646012878548069 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082P04LogArgument : Rat := ((22378843393010406882959221526148365543628761 : Rat) / 20631986582389615662979396202888244025000000)
def q11EdgeS005G017082P04AtanArgument : Rat := ((-893178646012878548069 : Rat) / 4645543595675000000000)
theorem q11EdgeS005G017082P04U_exact : q11EdgeS005G017082X - pinnedEdge 4 = q11EdgeS005G017082P04U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 32 - (24 : Int) * 4542244663422437845000) * (4542244663422437845000 : Int) = (-893178646012878548069 : Int) * 4542244663422437845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X - pinnedEdge 4) = N3.frac (-893178646012878548069) (4542244663422437845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082P04U = N3.frac (-893178646012878548069) (4542244663422437845000) := by simp only [q11EdgeS005G017082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-893178646012878548069 : Int) * 4542244663422437845000 = (-893178646012878548069 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X - pinnedEdge 4) = q11EdgeS005G017082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082P04LogArgument_exact : q11EdgeS005G017082P04U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082P04LogArgument := by
  have hBridge1 : q11EdgeS005G017082P04U = N3.frac (-893178646012878548069) (4542244663422437845000) := by simp only [q11EdgeS005G017082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-893178646012878548069 : Int) * (-893178646012878548069 : Int) * (20631986582389615662979396202888244025000000 : Int) = (797768093693399004253596526148365543628761 : Int) * 4542244663422437845000 * 4542244663422437845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P04U * q11EdgeS005G017082P04U) = N3.frac (797768093693399004253596526148365543628761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04U ^ 2) = (q11EdgeS005G017082P04U * q11EdgeS005G017082P04U) := pow_two q11EdgeS005G017082P04U
  have hBridge8 : (q11EdgeS005G017082P04U ^ 2) = N3.frac (797768093693399004253596526148365543628761) (20631986582389615662979396202888244025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((797768093693399004253596526148365543628761 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 20631986582389615662979396202888244025000000) * (20631986582389615662979396202888244025000000 : Int) = (22378843393010406882959221526148365543628761 : Int) * 20631986582389615662979396202888244025000000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082P04U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (22378843393010406882959221526148365543628761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082P04LogArgument = N3.frac (22378843393010406882959221526148365543628761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22378843393010406882959221526148365543628761 : Int) * 20631986582389615662979396202888244025000000 = (22378843393010406882959221526148365543628761 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082P04U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082P04AtanArgument_exact : q11EdgeS005G017082P04U / q11EdgeS005G017082Y = q11EdgeS005G017082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G017082P04U = N3.frac (-893178646012878548069) (4542244663422437845000) := by simp only [q11EdgeS005G017082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-893178646012878548069 : Int) * 908448932684487569 * (4645543595675000000000 : Int) = (-893178646012878548069 : Int) * 4542244663422437845000 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P04U / q11EdgeS005G017082Y) = N3.frac (-893178646012878548069) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082P04AtanArgument = N3.frac (-893178646012878548069) (4645543595675000000000) := by simp only [q11EdgeS005G017082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-893178646012878548069 : Int) * 4645543595675000000000 = (-893178646012878548069 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P04U / q11EdgeS005G017082Y) = q11EdgeS005G017082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082P04LogK : Int := 0
def q11EdgeS005G017082P04LogDown : Rat := ((1192604426555 : Rat) / 1099511627776)
def q11EdgeS005G017082P04LogUp : Rat := ((298151106639 : Rat) / 274877906944)
def q11EdgeS005G017082P04LogY : Rat := ((93092798779 : Rat) / 2292116054331)
theorem q11EdgeS005G017082P04LogK_exact : logRed q11EdgeS005G017082P04LogArgument = q11EdgeS005G017082P04LogK := by
  have hBridge1 : q11EdgeS005G017082P04LogArgument = N3.frac (22378843393010406882959221526148365543628761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20631986582389615662979396202888244025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (8368496917928939017817776259250762960292841 : Int) * 22378843393010406882959221526148365543628761 + (-9077035854660359278822232511478207498646334 : Int) * 20631986582389615662979396202888244025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082P04LogArgument.num = (22378843393010406882959221526148365543628761 : Int) ∧ q11EdgeS005G017082P04LogArgument.den = (20631986582389615662979396202888244025000000 : Nat) := N3.canonical hInt2 (8368496917928939017817776259250762960292841) (-9077035854660359278822232511478207498646334) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 22378843393010406882959221526148365543628761 := by decide +kernel
  have hInt6 : (22378843393010406882959221526148365543628761 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 22378843393010406882959221526148365543628761 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (22378843393010406882959221526148365543628761 : Int) * 1 * (41263973164779231325958792405776488050000000 : Int) = (22378843393010406882959221526148365543628761 : Int) * 20631986582389615662979396202888244025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P04LogArgument / pow2z (1 : Int)) = N3.frac (22378843393010406882959221526148365543628761) (41263973164779231325958792405776488050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (22378843393010406882959221526148365543628761 : Int) * 3 ≤ (4 : Int) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (41263973164779231325958792405776488050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (22378843393010406882959221526148365543628761 : Int) * 3 < (2 : Int) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G017082P04LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22378843393010406882959221526148365543628761 : Int) - (Nat.log2 20631986582389615662979396202888244025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G017082P04LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G017082P04LogDown_exact : rdn (q11EdgeS005G017082P04LogArgument / pow2z q11EdgeS005G017082P04LogK) = q11EdgeS005G017082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P04LogArgument = N3.frac (22378843393010406882959221526148365543628761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22378843393010406882959221526148365543628761 : Int) * 1 * (20631986582389615662979396202888244025000000 : Int) = (22378843393010406882959221526148365543628761 : Int) * 20631986582389615662979396202888244025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P04LogArgument / pow2z q11EdgeS005G017082P04LogK) = N3.frac (22378843393010406882959221526148365543628761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20631986582389615662979396202888244025000000 : Nat) := by decide +kernel
  have hInt17 : (1192604426555 : Int) * 20631986582389615662979396202888244025000000 ≤ (22378843393010406882959221526148365543628761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (22378843393010406882959221526148365543628761 : Int) * 1099511627776 < ((1192604426555 : Int)+1) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082P04LogArgument / pow2z q11EdgeS005G017082P04LogK)) = N3.frac (1192604426555) 1099511627776 := root129_rdn_cert (1192604426555 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P04LogDown = N3.frac (1192604426555) (1099511627776) := by simp only [q11EdgeS005G017082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1192604426555 : Int) * 1099511627776 = (1192604426555 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082P04LogArgument / pow2z q11EdgeS005G017082P04LogK)) = q11EdgeS005G017082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P04LogUp_exact : rup (q11EdgeS005G017082P04LogArgument / pow2z q11EdgeS005G017082P04LogK) = q11EdgeS005G017082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P04LogArgument = N3.frac (22378843393010406882959221526148365543628761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22378843393010406882959221526148365543628761 : Int) * 1 * (20631986582389615662979396202888244025000000 : Int) = (22378843393010406882959221526148365543628761 : Int) * 20631986582389615662979396202888244025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P04LogArgument / pow2z q11EdgeS005G017082P04LogK) = N3.frac (22378843393010406882959221526148365543628761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20631986582389615662979396202888244025000000 : Nat) := by decide +kernel
  have hInt17 : ((1192604426556 : Int)-1) * 20631986582389615662979396202888244025000000 < (22378843393010406882959221526148365543628761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (22378843393010406882959221526148365543628761 : Int) * 1099511627776 ≤ (1192604426556 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082P04LogArgument / pow2z q11EdgeS005G017082P04LogK)) = N3.frac (1192604426556) 1099511627776 := root129_rup_cert (1192604426556 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P04LogUp = N3.frac (298151106639) (274877906944) := by simp only [q11EdgeS005G017082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1192604426556 : Int) * 274877906944 = (298151106639 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082P04LogArgument / pow2z q11EdgeS005G017082P04LogK)) = q11EdgeS005G017082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P04LogY_exact : logCoordinate q11EdgeS005G017082P04LogDown = q11EdgeS005G017082P04LogY := by
  have hBridge1 : q11EdgeS005G017082P04LogDown = N3.frac (1192604426555) (1099511627776) := by simp only [q11EdgeS005G017082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1192604426555 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (93092798779 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082P04LogDown - (1 : Rat)) = N3.frac (93092798779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1192604426555 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2292116054331 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P04LogDown + (1 : Rat)) = N3.frac (2292116054331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (93092798779 : Int) * 1099511627776 * (2292116054331 : Int) = (93092798779 : Int) * 1099511627776 * (2292116054331 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082P04LogDown - (1 : Rat)) / (q11EdgeS005G017082P04LogDown + (1 : Rat))) = N3.frac (93092798779) (2292116054331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082P04LogDown = ((q11EdgeS005G017082P04LogDown - (1 : Rat)) / (q11EdgeS005G017082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082P04LogDown = N3.frac (93092798779) (2292116054331) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93092798779 : Int) * 2292116054331 = (93092798779 : Int) * 2292116054331 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082P04LogDown = q11EdgeS005G017082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082P04LogH0 : Rat := ((57108658659004658694121751298235502622494594121176985323569189175797973895701499937437608172433198173461733679429323278917316 : Rat) / 57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755)
def q11EdgeS005G017082P04LogH1 : Rat := ((3624921922887105038579818427833867613143227103702078730340158091442009505686466555813194023144623921 : Rat) / 10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955)
def q11EdgeS005G017082P04LogH2 : Rat := ((414055572977501356091755144046265870982459175799310585547658482190989835296 : Rat) / 2067838340890424856831419621242459802205415323591640050013621661576244298155)
def q11EdgeS005G017082P04LogH3 : Rat := ((11259857939529688460986588819742591508953178406213 : Rat) / 78717877067304083460701108226999861921866865884871)
def q11EdgeS005G017082P04LogH4 : Rat := ((714441388819772785647540 : Rat) / 6421306230193447686937019)
def q11EdgeS005G017082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P04LogP1 : Rat := ((8666269184507383890841 : Rat) / 5253796006521911743857561)
def q11EdgeS005G017082P04LogP2 : Rat := ((75104221578342276611564194700172951803687281 : Rat) / 27602372478145587706999089897779172362213056868721)
def q11EdgeS005G017082P04LogP3 : Rat := ((650873401090802185766206612973902286408628924604831525444204093321 : Rat) / 145017234296211613336229427983237440674146009706426704806150090552100249481)
def q11EdgeS005G017082P04LogP4 : Rat := ((5640644098888733647035885785144669160994045653062866922670990903121620083785707641172961 : Rat) / 761890966422288992717634809711444573914344925192297576066629756016139887914802724207313197428175841)
def q11EdgeS005G017082P04LogP5 : Rat := ((48883340134972852999834521964115271028217419047602740741321139662470233172814340281069162288178665241224750201 : Rat) / 4002819716794541862232452150323597176179458143752145999963216788530791936391401605950697856351532968502081129386504765383801)
def q11EdgeS005G017082P04LogP6 : Rat := ((423636184247508255944014415049949705618952692738776457937316331295652851607483976103686628028667119163474536754482765573131676809041 : Rat) / 21029998242922333777136327146314475538621926049622551907138483894540735769293575991167398236750920284769036236962350192040513169075892056982440769361)
theorem q11EdgeS005G017082P04LogH6_exact : hsum (q11EdgeS005G017082P04LogY ^ 2) 6 0 = q11EdgeS005G017082P04LogH6 := by
  have hBridge1 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge8 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082P04LogH5_exact : hsum (q11EdgeS005G017082P04LogY ^ 2) 5 1 = q11EdgeS005G017082P04LogH5 := by
  have hBridge1 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge8 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8666269184507383890841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5253796006521911743857561 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH6)) = q11EdgeS005G017082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P04LogY ^ 2) 5 0 q11EdgeS005G017082P04LogH6 q11EdgeS005G017082P04LogH5 q11EdgeS005G017082P04LogH6_exact hBridge32
theorem q11EdgeS005G017082P04LogH4_exact : hsum (q11EdgeS005G017082P04LogY ^ 2) 4 2 = q11EdgeS005G017082P04LogH4 := by
  have hBridge1 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge8 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P04LogH4 = N3.frac (714441388819772785647540) (6421306230193447686937019) := by simp only [q11EdgeS005G017082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57791756071741029182433171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8666269184507383890841 : Int) * (1 : Int) * (57791756071741029182433171 : Int) = (8666269184507383890841 : Int) * 5253796006521911743857561 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH5) = N3.frac (8666269184507383890841) (57791756071741029182433171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57791756071741029182433171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6421306230193447686937019 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 57791756071741029182433171 + (8666269184507383890841 : Int) * 9) * (6421306230193447686937019 : Int) = (714441388819772785647540 : Int) * 9 * 57791756071741029182433171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH5)) = N3.frac (714441388819772785647540) (6421306230193447686937019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6421306230193447686937019 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6421306230193447686937019 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (714441388819772785647540 : Int) * 6421306230193447686937019 = (714441388819772785647540 : Int) * 6421306230193447686937019 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH5)) = q11EdgeS005G017082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P04LogY ^ 2) 4 1 q11EdgeS005G017082P04LogH5 q11EdgeS005G017082P04LogH4 q11EdgeS005G017082P04LogH5_exact hBridge32
theorem q11EdgeS005G017082P04LogH3_exact : hsum (q11EdgeS005G017082P04LogY ^ 2) 3 3 = q11EdgeS005G017082P04LogH3 := by
  have hBridge1 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge8 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P04LogH3 = N3.frac (11259857939529688460986588819742591508953178406213) (78717877067304083460701108226999861921866865884871) := by simp only [q11EdgeS005G017082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P04LogH4 = N3.frac (714441388819772785647540) (6421306230193447686937019) := by simp only [q11EdgeS005G017082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6421306230193447686937019 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11245411009614869065814444032428551703123837983553 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8666269184507383890841 : Int) * (714441388819772785647540 : Int) * (11245411009614869065814444032428551703123837983553 : Int) = (2063847130688485024592112473434257975620060380 : Int) * 5253796006521911743857561 * 6421306230193447686937019 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH4) = N3.frac (2063847130688485024592112473434257975620060380) (11245411009614869065814444032428551703123837983553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11245411009614869065814444032428551703123837983553 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (78717877067304083460701108226999861921866865884871 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11245411009614869065814444032428551703123837983553 + (2063847130688485024592112473434257975620060380 : Int) * 7) * (78717877067304083460701108226999861921866865884871 : Int) = (11259857939529688460986588819742591508953178406213 : Int) * 7 * 11245411009614869065814444032428551703123837983553 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH4)) = N3.frac (11259857939529688460986588819742591508953178406213) (78717877067304083460701108226999861921866865884871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78717877067304083460701108226999861921866865884871 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (78717877067304083460701108226999861921866865884871 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11259857939529688460986588819742591508953178406213 : Int) * 78717877067304083460701108226999861921866865884871 = (11259857939529688460986588819742591508953178406213 : Int) * 78717877067304083460701108226999861921866865884871 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH4)) = q11EdgeS005G017082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P04LogY ^ 2) 3 2 q11EdgeS005G017082P04LogH4 q11EdgeS005G017082P04LogH3 q11EdgeS005G017082P04LogH4_exact hBridge32
theorem q11EdgeS005G017082P04LogH2_exact : hsum (q11EdgeS005G017082P04LogY ^ 2) 2 4 = q11EdgeS005G017082P04LogH2 := by
  have hBridge1 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge8 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P04LogH2 = N3.frac (414055572977501356091755144046265870982459175799310585547658482190989835296) (2067838340890424856831419621242459802205415323591640050013621661576244298155) := by simp only [q11EdgeS005G017082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P04LogH3 = N3.frac (11259857939529688460986588819742591508953178406213) (78717877067304083460701108226999861921866865884871) := by simp only [q11EdgeS005G017082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (78717877067304083460701108226999861921866865884871 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (413567668178084971366283924248491960441083064718328010002724332315248859631 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8666269184507383890841 : Int) * (11259857939529688460986588819742591508953178406213 : Int) * (413567668178084971366283924248491960441083064718328010002724332315248859631 : Int) = (97580959883276945094243959554782108275222216196515108986829975148195133 : Int) * 5253796006521911743857561 * 78717877067304083460701108226999861921866865884871 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH3) = N3.frac (97580959883276945094243959554782108275222216196515108986829975148195133) (413567668178084971366283924248491960441083064718328010002724332315248859631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (413567668178084971366283924248491960441083064718328010002724332315248859631 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2067838340890424856831419621242459802205415323591640050013621661576244298155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 413567668178084971366283924248491960441083064718328010002724332315248859631 + (97580959883276945094243959554782108275222216196515108986829975148195133 : Int) * 5) * (2067838340890424856831419621242459802205415323591640050013621661576244298155 : Int) = (414055572977501356091755144046265870982459175799310585547658482190989835296 : Int) * 5 * 413567668178084971366283924248491960441083064718328010002724332315248859631 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH3)) = N3.frac (414055572977501356091755144046265870982459175799310585547658482190989835296) (2067838340890424856831419621242459802205415323591640050013621661576244298155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2067838340890424856831419621242459802205415323591640050013621661576244298155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2067838340890424856831419621242459802205415323591640050013621661576244298155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (414055572977501356091755144046265870982459175799310585547658482190989835296 : Int) * 2067838340890424856831419621242459802205415323591640050013621661576244298155 = (414055572977501356091755144046265870982459175799310585547658482190989835296 : Int) * 2067838340890424856831419621242459802205415323591640050013621661576244298155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH3)) = q11EdgeS005G017082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P04LogY ^ 2) 2 3 q11EdgeS005G017082P04LogH3 q11EdgeS005G017082P04LogH2 q11EdgeS005G017082P04LogH3_exact hBridge32
theorem q11EdgeS005G017082P04LogH1_exact : hsum (q11EdgeS005G017082P04LogY ^ 2) 1 5 = q11EdgeS005G017082P04LogH1 := by
  have hBridge1 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge8 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P04LogH1 = N3.frac (3624921922887105038579818427833867613143227103702078730340158091442009505686466555813194023144623921) (10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955) := by simp only [q11EdgeS005G017082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P04LogH2 = N3.frac (414055572977501356091755144046265870982459175799310585547658482190989835296) (2067838340890424856831419621242459802205415323591640050013621661576244298155) := by simp only [q11EdgeS005G017082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2067838340890424856831419621242459802205415323591640050013621661576244298155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8666269184507383890841 : Int) * (414055572977501356091755144046265870982459175799310585547658482190989835296 : Int) * (10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 : Int) = (3588317052768468255257912538729823550353076553503831751856164698628556955614101247569566232923936 : Int) * 5253796006521911743857561 * 2067838340890424856831419621242459802205415323591640050013621661576244298155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH2) = N3.frac (3588317052768468255257912538729823550353076553503831751856164698628556955614101247569566232923936) (10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 + (3588317052768468255257912538729823550353076553503831751856164698628556955614101247569566232923936 : Int) * 3) * (10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 : Int) = (3624921922887105038579818427833867613143227103702078730340158091442009505686466555813194023144623921 : Int) * 3 * 10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH2)) = N3.frac (3624921922887105038579818427833867613143227103702078730340158091442009505686466555813194023144623921) (10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3624921922887105038579818427833867613143227103702078730340158091442009505686466555813194023144623921 : Int) * 10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 = (3624921922887105038579818427833867613143227103702078730340158091442009505686466555813194023144623921 : Int) * 10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH2)) = q11EdgeS005G017082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P04LogY ^ 2) 1 4 q11EdgeS005G017082P04LogH2 q11EdgeS005G017082P04LogH1 q11EdgeS005G017082P04LogH2_exact hBridge32
theorem q11EdgeS005G017082P04LogH0_exact : hsum (q11EdgeS005G017082P04LogY ^ 2) 0 6 = q11EdgeS005G017082P04LogH0 := by
  have hBridge1 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge8 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P04LogH0 = N3.frac (57108658659004658694121751298235502622494594121176985323569189175797973895701499937437608172433198173461733679429323278917316) (57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755) := by simp only [q11EdgeS005G017082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P04LogH1 = N3.frac (3624921922887105038579818427833867613143227103702078730340158091442009505686466555813194023144623921) (10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955) := by simp only [q11EdgeS005G017082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8666269184507383890841 : Int) * (3624921922887105038579818427833867613143227103702078730340158091442009505686466555813194023144623921 : Int) * (57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 : Int) = (31414549156561769696044710287913258454172441748236805575172006007051839750032593325805405939116955932058315955088661407561 : Int) * 5253796006521911743857561 * 10864000817503009710973681545885413368778622081445724695764905780230142846192557363696873370735099955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH1) = N3.frac (31414549156561769696044710287913258454172441748236805575172006007051839750032593325805405939116955932058315955088661407561) (57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 + (31414549156561769696044710287913258454172441748236805575172006007051839750032593325805405939116955932058315955088661407561 : Int) * 1) * (57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 : Int) = (57108658659004658694121751298235502622494594121176985323569189175797973895701499937437608172433198173461733679429323278917316 : Int) * 1 * 57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH1)) = N3.frac (57108658659004658694121751298235502622494594121176985323569189175797973895701499937437608172433198173461733679429323278917316) (57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57108658659004658694121751298235502622494594121176985323569189175797973895701499937437608172433198173461733679429323278917316 : Int) * 57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 = (57108658659004658694121751298235502622494594121176985323569189175797973895701499937437608172433198173461733679429323278917316 : Int) * 57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P04LogY ^ 2) * q11EdgeS005G017082P04LogH1)) = q11EdgeS005G017082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P04LogY ^ 2) 0 5 q11EdgeS005G017082P04LogH1 q11EdgeS005G017082P04LogH0 q11EdgeS005G017082P04LogH1_exact hBridge32
theorem q11EdgeS005G017082P04LogP0_exact : (q11EdgeS005G017082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P04LogP0 := by
  have hBridge1 : q11EdgeS005G017082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082P04LogP1_exact : (q11EdgeS005G017082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P04LogP1 := by
  have hBridge1 : q11EdgeS005G017082P04LogP1 = N3.frac (8666269184507383890841) (5253796006521911743857561) := by simp only [q11EdgeS005G017082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge10 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8666269184507383890841 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 1 * 5253796006521911743857561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P04LogP0 * (q11EdgeS005G017082P04LogY ^ 2)) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8666269184507383890841 : Int) * 5253796006521911743857561 = (8666269184507383890841 : Int) * 5253796006521911743857561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P04LogP0 * (q11EdgeS005G017082P04LogY ^ 2)) = q11EdgeS005G017082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P04LogY ^ 2) 0 q11EdgeS005G017082P04LogP0 q11EdgeS005G017082P04LogP1 q11EdgeS005G017082P04LogP0_exact hBridge19
theorem q11EdgeS005G017082P04LogP2_exact : (q11EdgeS005G017082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P04LogP2 := by
  have hBridge1 : q11EdgeS005G017082P04LogP2 = N3.frac (75104221578342276611564194700172951803687281) (27602372478145587706999089897779172362213056868721) := by simp only [q11EdgeS005G017082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P04LogP1 = N3.frac (8666269184507383890841) (5253796006521911743857561) := by simp only [q11EdgeS005G017082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge10 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge9.trans hBridge8
  have hInt11 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (27602372478145587706999089897779172362213056868721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8666269184507383890841 : Int) * (8666269184507383890841 : Int) * (27602372478145587706999089897779172362213056868721 : Int) = (75104221578342276611564194700172951803687281 : Int) * 5253796006521911743857561 * 5253796006521911743857561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P04LogP1 * (q11EdgeS005G017082P04LogY ^ 2)) = N3.frac (75104221578342276611564194700172951803687281) (27602372478145587706999089897779172362213056868721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27602372478145587706999089897779172362213056868721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (27602372478145587706999089897779172362213056868721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75104221578342276611564194700172951803687281 : Int) * 27602372478145587706999089897779172362213056868721 = (75104221578342276611564194700172951803687281 : Int) * 27602372478145587706999089897779172362213056868721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P04LogP1 * (q11EdgeS005G017082P04LogY ^ 2)) = q11EdgeS005G017082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P04LogY ^ 2) 1 q11EdgeS005G017082P04LogP1 q11EdgeS005G017082P04LogP2 q11EdgeS005G017082P04LogP1_exact hBridge19
theorem q11EdgeS005G017082P04LogP3_exact : (q11EdgeS005G017082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P04LogP3 := by
  have hBridge1 : q11EdgeS005G017082P04LogP3 = N3.frac (650873401090802185766206612973902286408628924604831525444204093321) (145017234296211613336229427983237440674146009706426704806150090552100249481) := by simp only [q11EdgeS005G017082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P04LogP2 = N3.frac (75104221578342276611564194700172951803687281) (27602372478145587706999089897779172362213056868721) := by simp only [q11EdgeS005G017082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge10 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge9.trans hBridge8
  have hInt11 : (27602372478145587706999089897779172362213056868721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (145017234296211613336229427983237440674146009706426704806150090552100249481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75104221578342276611564194700172951803687281 : Int) * (8666269184507383890841 : Int) * (145017234296211613336229427983237440674146009706426704806150090552100249481 : Int) = (650873401090802185766206612973902286408628924604831525444204093321 : Int) * 27602372478145587706999089897779172362213056868721 * 5253796006521911743857561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P04LogP2 * (q11EdgeS005G017082P04LogY ^ 2)) = N3.frac (650873401090802185766206612973902286408628924604831525444204093321) (145017234296211613336229427983237440674146009706426704806150090552100249481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145017234296211613336229427983237440674146009706426704806150090552100249481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (145017234296211613336229427983237440674146009706426704806150090552100249481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (650873401090802185766206612973902286408628924604831525444204093321 : Int) * 145017234296211613336229427983237440674146009706426704806150090552100249481 = (650873401090802185766206612973902286408628924604831525444204093321 : Int) * 145017234296211613336229427983237440674146009706426704806150090552100249481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P04LogP2 * (q11EdgeS005G017082P04LogY ^ 2)) = q11EdgeS005G017082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P04LogY ^ 2) 2 q11EdgeS005G017082P04LogP2 q11EdgeS005G017082P04LogP3 q11EdgeS005G017082P04LogP2_exact hBridge19
theorem q11EdgeS005G017082P04LogP4_exact : (q11EdgeS005G017082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P04LogP4 := by
  have hBridge1 : q11EdgeS005G017082P04LogP4 = N3.frac (5640644098888733647035885785144669160994045653062866922670990903121620083785707641172961) (761890966422288992717634809711444573914344925192297576066629756016139887914802724207313197428175841) := by simp only [q11EdgeS005G017082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P04LogP3 = N3.frac (650873401090802185766206612973902286408628924604831525444204093321) (145017234296211613336229427983237440674146009706426704806150090552100249481) := by simp only [q11EdgeS005G017082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge10 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge9.trans hBridge8
  have hInt11 : (145017234296211613336229427983237440674146009706426704806150090552100249481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (761890966422288992717634809711444573914344925192297576066629756016139887914802724207313197428175841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (650873401090802185766206612973902286408628924604831525444204093321 : Int) * (8666269184507383890841 : Int) * (761890966422288992717634809711444573914344925192297576066629756016139887914802724207313197428175841 : Int) = (5640644098888733647035885785144669160994045653062866922670990903121620083785707641172961 : Int) * 145017234296211613336229427983237440674146009706426704806150090552100249481 * 5253796006521911743857561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P04LogP3 * (q11EdgeS005G017082P04LogY ^ 2)) = N3.frac (5640644098888733647035885785144669160994045653062866922670990903121620083785707641172961) (761890966422288992717634809711444573914344925192297576066629756016139887914802724207313197428175841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (761890966422288992717634809711444573914344925192297576066629756016139887914802724207313197428175841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (761890966422288992717634809711444573914344925192297576066629756016139887914802724207313197428175841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5640644098888733647035885785144669160994045653062866922670990903121620083785707641172961 : Int) * 761890966422288992717634809711444573914344925192297576066629756016139887914802724207313197428175841 = (5640644098888733647035885785144669160994045653062866922670990903121620083785707641172961 : Int) * 761890966422288992717634809711444573914344925192297576066629756016139887914802724207313197428175841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P04LogP3 * (q11EdgeS005G017082P04LogY ^ 2)) = q11EdgeS005G017082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P04LogY ^ 2) 3 q11EdgeS005G017082P04LogP3 q11EdgeS005G017082P04LogP4 q11EdgeS005G017082P04LogP3_exact hBridge19
theorem q11EdgeS005G017082P04LogP5_exact : (q11EdgeS005G017082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P04LogP5 := by
  have hBridge1 : q11EdgeS005G017082P04LogP5 = N3.frac (48883340134972852999834521964115271028217419047602740741321139662470233172814340281069162288178665241224750201) (4002819716794541862232452150323597176179458143752145999963216788530791936391401605950697856351532968502081129386504765383801) := by simp only [q11EdgeS005G017082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P04LogP4 = N3.frac (5640644098888733647035885785144669160994045653062866922670990903121620083785707641172961) (761890966422288992717634809711444573914344925192297576066629756016139887914802724207313197428175841) := by simp only [q11EdgeS005G017082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge10 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge9.trans hBridge8
  have hInt11 : (761890966422288992717634809711444573914344925192297576066629756016139887914802724207313197428175841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4002819716794541862232452150323597176179458143752145999963216788530791936391401605950697856351532968502081129386504765383801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5640644098888733647035885785144669160994045653062866922670990903121620083785707641172961 : Int) * (8666269184507383890841 : Int) * (4002819716794541862232452150323597176179458143752145999963216788530791936391401605950697856351532968502081129386504765383801 : Int) = (48883340134972852999834521964115271028217419047602740741321139662470233172814340281069162288178665241224750201 : Int) * 761890966422288992717634809711444573914344925192297576066629756016139887914802724207313197428175841 * 5253796006521911743857561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P04LogP4 * (q11EdgeS005G017082P04LogY ^ 2)) = N3.frac (48883340134972852999834521964115271028217419047602740741321139662470233172814340281069162288178665241224750201) (4002819716794541862232452150323597176179458143752145999963216788530791936391401605950697856351532968502081129386504765383801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4002819716794541862232452150323597176179458143752145999963216788530791936391401605950697856351532968502081129386504765383801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4002819716794541862232452150323597176179458143752145999963216788530791936391401605950697856351532968502081129386504765383801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (48883340134972852999834521964115271028217419047602740741321139662470233172814340281069162288178665241224750201 : Int) * 4002819716794541862232452150323597176179458143752145999963216788530791936391401605950697856351532968502081129386504765383801 = (48883340134972852999834521964115271028217419047602740741321139662470233172814340281069162288178665241224750201 : Int) * 4002819716794541862232452150323597176179458143752145999963216788530791936391401605950697856351532968502081129386504765383801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P04LogP4 * (q11EdgeS005G017082P04LogY ^ 2)) = q11EdgeS005G017082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P04LogY ^ 2) 4 q11EdgeS005G017082P04LogP4 q11EdgeS005G017082P04LogP5 q11EdgeS005G017082P04LogP4_exact hBridge19
theorem q11EdgeS005G017082P04LogP6_exact : (q11EdgeS005G017082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P04LogP6 := by
  have hBridge1 : q11EdgeS005G017082P04LogP6 = N3.frac (423636184247508255944014415049949705618952692738776457937316331295652851607483976103686628028667119163474536754482765573131676809041) (21029998242922333777136327146314475538621926049622551907138483894540735769293575991167398236750920284769036236962350192040513169075892056982440769361) := by simp only [q11EdgeS005G017082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P04LogP5 = N3.frac (48883340134972852999834521964115271028217419047602740741321139662470233172814340281069162288178665241224750201) (4002819716794541862232452150323597176179458143752145999963216788530791936391401605950697856351532968502081129386504765383801) := by simp only [q11EdgeS005G017082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge10 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge9.trans hBridge8
  have hInt11 : (4002819716794541862232452150323597176179458143752145999963216788530791936391401605950697856351532968502081129386504765383801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21029998242922333777136327146314475538621926049622551907138483894540735769293575991167398236750920284769036236962350192040513169075892056982440769361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (48883340134972852999834521964115271028217419047602740741321139662470233172814340281069162288178665241224750201 : Int) * (8666269184507383890841 : Int) * (21029998242922333777136327146314475538621926049622551907138483894540735769293575991167398236750920284769036236962350192040513169075892056982440769361 : Int) = (423636184247508255944014415049949705618952692738776457937316331295652851607483976103686628028667119163474536754482765573131676809041 : Int) * 4002819716794541862232452150323597176179458143752145999963216788530791936391401605950697856351532968502081129386504765383801 * 5253796006521911743857561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P04LogP5 * (q11EdgeS005G017082P04LogY ^ 2)) = N3.frac (423636184247508255944014415049949705618952692738776457937316331295652851607483976103686628028667119163474536754482765573131676809041) (21029998242922333777136327146314475538621926049622551907138483894540735769293575991167398236750920284769036236962350192040513169075892056982440769361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21029998242922333777136327146314475538621926049622551907138483894540735769293575991167398236750920284769036236962350192040513169075892056982440769361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21029998242922333777136327146314475538621926049622551907138483894540735769293575991167398236750920284769036236962350192040513169075892056982440769361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (423636184247508255944014415049949705618952692738776457937316331295652851607483976103686628028667119163474536754482765573131676809041 : Int) * 21029998242922333777136327146314475538621926049622551907138483894540735769293575991167398236750920284769036236962350192040513169075892056982440769361 = (423636184247508255944014415049949705618952692738776457937316331295652851607483976103686628028667119163474536754482765573131676809041 : Int) * 21029998242922333777136327146314475538621926049622551907138483894540735769293575991167398236750920284769036236962350192040513169075892056982440769361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P04LogP5 * (q11EdgeS005G017082P04LogY ^ 2)) = q11EdgeS005G017082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P04LogY ^ 2) 5 q11EdgeS005G017082P04LogP5 q11EdgeS005G017082P04LogP6 q11EdgeS005G017082P04LogP5_exact hBridge19
def q11EdgeS005G017082P04LogPositive : QI := ⟨((44680525767 : Rat) / 549755813888), ((5585065721 : Rat) / 68719476736)⟩
theorem q11EdgeS005G017082P04LogPositive_exact : logPos q11EdgeS005G017082P04LogArgument q11EdgeS005G017082P04LogK = q11EdgeS005G017082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082P04LogArgument q11EdgeS005G017082P04LogK q11EdgeS005G017082P04LogDown q11EdgeS005G017082P04LogUp q11EdgeS005G017082P04LogY q11EdgeS005G017082P04LogH0 q11EdgeS005G017082P04LogP6 q11EdgeS005G017082P04LogPositive
    q11EdgeS005G017082P04LogDown_exact q11EdgeS005G017082P04LogUp_exact q11EdgeS005G017082P04LogY_exact q11EdgeS005G017082P04LogH0_exact q11EdgeS005G017082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P04LogDown = N3.frac (1192604426555) (1099511627776) := by simp only [q11EdgeS005G017082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P04LogUp = N3.frac (298151106639) (274877906944) := by simp only [q11EdgeS005G017082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P04LogY = N3.frac (93092798779) (2292116054331) := by simp only [q11EdgeS005G017082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082P04LogH0 = N3.frac (57108658659004658694121751298235502622494594121176985323569189175797973895701499937437608172433198173461733679429323278917316) (57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755) := by simp only [q11EdgeS005G017082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P04LogP6 = N3.frac (423636184247508255944014415049949705618952692738776457937316331295652851607483976103686628028667119163474536754482765573131676809041) (21029998242922333777136327146314475538621926049622551907138483894540735769293575991167398236750920284769036236962350192040513169075892056982440769361) := by simp only [q11EdgeS005G017082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1192604426555 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2292116054331 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2292116054331 ≤ (93092798779 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G017082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93092798779 : Int) * (57108658659004658694121751298235502622494594121176985323569189175797973895701499937437608172433198173461733679429323278917316 : Int) * (130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905 : Int) = (5316404869081316668235449103733719663389816049538005437372862734026745640628434466724360346463369652381503511275601283556390191366757164 : Int) * 2292116054331 * 57077244109848096924425706587947589364040421679428748517994017169790922055951467344111802766494081217529675363474234617509755 := by decide +kernel
  have hBridge21 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogH0) = N3.frac (5316404869081316668235449103733719663389816049538005437372862734026745640628434466724360346463369652381503511275601283556390191366757164) (130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (5316404869081316668235449103733719663389816049538005437372862734026745640628434466724360346463369652381503511275601283556390191366757164 : Int) * (130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905 : Int) = (10632809738162633336470898207467439326779632099076010874745725468053491281256868933448720692926739304763007022551202567112780382733514328 : Int) * 1 * 130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogH0)) = N3.frac (10632809738162633336470898207467439326779632099076010874745725468053491281256868933448720692926739304763007022551202567112780382733514328) (130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (21029998242922333777136327146314475538621926049622551907138483894540735769293575991167398236750920284769036236962350192040513169075892056982440769361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (48203196595155002544127926078895540600095705138024509389225500817160101582862829308059929352944486000357914255107702063180581166802678387144655554417647316152491 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (93092798779 : Int) * (423636184247508255944014415049949705618952692738776457937316331295652851607483976103686628028667119163474536754482765573131676809041 : Int) * (48203196595155002544127926078895540600095705138024509389225500817160101582862829308059929352944486000357914255107702063180581166802678387144655554417647316152491 : Int) = (39437478055656655602737364629720357179255448673851131209420946624576711272133052477887343703145729567858949856575303821722975798054914620960939 : Int) * 2292116054331 * 21029998242922333777136327146314475538621926049622551907138483894540735769293575991167398236750920284769036236962350192040513169075892056982440769361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogP6) = N3.frac (39437478055656655602737364629720357179255448673851131209420946624576711272133052477887343703145729567858949856575303821722975798054914620960939) (48203196595155002544127926078895540600095705138024509389225500817160101582862829308059929352944486000357914255107702063180581166802678387144655554417647316152491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2292116054331 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (93092798779 : Int) * (93092798779 : Int) * (5253796006521911743857561 : Int) = (8666269184507383890841 : Int) * 2292116054331 * 2292116054331 := by decide +kernel
  have hBridge36 : (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) = N3.frac (8666269184507383890841) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G017082P04LogY ^ 2) = (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogY) := pow_two q11EdgeS005G017082P04LogY
  have hBridge38 : (q11EdgeS005G017082P04LogY ^ 2) = N3.frac (8666269184507383890841) (5253796006521911743857561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5253796006521911743857561 - (8666269184507383890841 : Int) * 1) * (5253796006521911743857561 : Int) = (5245129737337404359966720 : Int) * 1 * 5253796006521911743857561 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G017082P04LogY ^ 2)) = N3.frac (5245129737337404359966720) (5253796006521911743857561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48203196595155002544127926078895540600095705138024509389225500817160101582862829308059929352944486000357914255107702063180581166802678387144655554417647316152491 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5253796006521911743857561 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (48123684205117633324362990480580118818696909665515805522771876407431285812572475884127798745336316338632599254945428247746305504708638344240947472950767197880320 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5245129737337404359966720 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (39437478055656655602737364629720357179255448673851131209420946624576711272133052477887343703145729567858949856575303821722975798054914620960939 : Int) * 5253796006521911743857561 * (48123684205117633324362990480580118818696909665515805522771876407431285812572475884127798745336316338632599254945428247746305504708638344240947472950767197880320 : Int) = (39437478055656655602737364629720357179255448673851131209420946624576711272133052477887343703145729567858949856575303821722975798054914620960939 : Int) * 48203196595155002544127926078895540600095705138024509389225500817160101582862829308059929352944486000357914255107702063180581166802678387144655554417647316152491 * (5245129737337404359966720 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogP6) / ((1 : Rat) - (q11EdgeS005G017082P04LogY ^ 2))) = N3.frac (39437478055656655602737364629720357179255448673851131209420946624576711272133052477887343703145729567858949856575303821722975798054914620960939) (48123684205117633324362990480580118818696909665515805522771876407431285812572475884127798745336316338632599254945428247746305504708638344240947472950767197880320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (48123684205117633324362990480580118818696909665515805522771876407431285812572475884127798745336316338632599254945428247746305504708638344240947472950767197880320 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (24061842102558816662181495240290059409348454832757902761385938203715642906286237942063899372668158169316299627472714123873152752354319172120473736475383598940160 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (39437478055656655602737364629720357179255448673851131209420946624576711272133052477887343703145729567858949856575303821722975798054914620960939 : Int) * (24061842102558816662181495240290059409348454832757902761385938203715642906286237942063899372668158169316299627472714123873152752354319172120473736475383598940160 : Int) = (39437478055656655602737364629720357179255448673851131209420946624576711272133052477887343703145729567858949856575303821722975798054914620960939 : Int) * 1 * 48123684205117633324362990480580118818696909665515805522771876407431285812572475884127798745336316338632599254945428247746305504708638344240947472950767197880320 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogP6) / ((1 : Rat) - (q11EdgeS005G017082P04LogY ^ 2)))) = N3.frac (39437478055656655602737364629720357179255448673851131209420946624576711272133052477887343703145729567858949856575303821722975798054914620960939) (24061842102558816662181495240290059409348454832757902761385938203715642906286237942063899372668158169316299627472714123873152752354319172120473736475383598940160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G017082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G017082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G017082P04LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G017082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((298151106639 : Int) * 1099511627776 - (1192604426555 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G017082P04LogUp - q11EdgeS005G017082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1192604426555 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1192604426555 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1192604426555 : Int) = (1 : Int) * 1099511627776 * (1192604426555 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G017082P04LogUp - q11EdgeS005G017082P04LogDown) / q11EdgeS005G017082P04LogDown) = N3.frac (1) (1192604426555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (24061842102558816662181495240290059409348454832757902761385938203715642906286237942063899372668158169316299627472714123873152752354319172120473736475383598940160 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((10632809738162633336470898207467439326779632099076010874745725468053491281256868933448720692926739304763007022551202567112780382733514328 : Int) * 24061842102558816662181495240290059409348454832757902761385938203715642906286237942063899372668158169316299627472714123873152752354319172120473736475383598940160 - (39437478055656655602737364629720357179255448673851131209420946624576711272133052477887343703145729567858949856575303821722975798054914620960939 : Int) * 130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905) * (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 : Int) = (150580259682536431156514195352319218767358174342522717197281981009583350025168249154561631901949214025592680169735781908074193341237918434606223664352780738550929 : Int) * 130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905 * 24061842102558816662181495240290059409348454832757902761385938203715642906286237942063899372668158169316299627472714123873152752354319172120473736475383598940160 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogP6) / ((1 : Rat) - (q11EdgeS005G017082P04LogY ^ 2))))) = N3.frac (150580259682536431156514195352319218767358174342522717197281981009583350025168249154561631901949214025592680169735781908074193341237918434606223664352780738550929) (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G017082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((150580259682536431156514195352319218767358174342522717197281981009583350025168249154561631901949214025592680169735781908074193341237918434606223664352780738550929 : Int) * 1 + (0 : Int) * 1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320) * (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 : Int) = (150580259682536431156514195352319218767358174342522717197281981009583350025168249154561631901949214025592680169735781908074193341237918434606223664352780738550929 : Int) * 1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogP6) / ((1 : Rat) - (q11EdgeS005G017082P04LogY ^ 2))))) + ((q11EdgeS005G017082P04LogK : Rat) * L2.lo)) = N3.frac (150580259682536431156514195352319218767358174342522717197281981009583350025168249154561631901949214025592680169735781908074193341237918434606223664352780738550929) (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (24061842102558816662181495240290059409348454832757902761385938203715642906286237942063899372668158169316299627472714123873152752354319172120473736475383598940160 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (370552368379405776597595026700466914903966204424471702525343448337220900756808064307784050339089635807471014263079797507646552386256515250655295541720907423678464 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((10632809738162633336470898207467439326779632099076010874745725468053491281256868933448720692926739304763007022551202567112780382733514328 : Int) * 24061842102558816662181495240290059409348454832757902761385938203715642906286237942063899372668158169316299627472714123873152752354319172120473736475383598940160 + (39437478055656655602737364629720357179255448673851131209420946624576711272133052477887343703145729567858949856575303821722975798054914620960939 : Int) * 130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905) * (370552368379405776597595026700466914903966204424471702525343448337220900756808064307784050339089635807471014263079797507646552386256515250655295541720907423678464 : Int) = (30116051936507287445977163184688836317782465463891544560524215356531511255198805867875033562087859124048722090835627071670494250766941395988899312961926473307107 : Int) * 130827667561152330262183906882513141372527352915845655603113710390285435951109839744815341182863703570389176005029900927466630595502498905 * 24061842102558816662181495240290059409348454832757902761385938203715642906286237942063899372668158169316299627472714123873152752354319172120473736475383598940160 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogP6) / ((1 : Rat) - (q11EdgeS005G017082P04LogY ^ 2))))) = N3.frac (30116051936507287445977163184688836317782465463891544560524215356531511255198805867875033562087859124048722090835627071670494250766941395988899312961926473307107) (370552368379405776597595026700466914903966204424471702525343448337220900756808064307784050339089635807471014263079797507646552386256515250655295541720907423678464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (370552368379405776597595026700466914903966204424471702525343448337220900756808064307784050339089635807471014263079797507646552386256515250655295541720907423678464 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1192604426555 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((30116051936507287445977163184688836317782465463891544560524215356531511255198805867875033562087859124048722090835627071670494250766941395988899312961926473307107 : Int) * 1192604426555 + (1 : Int) * 370552368379405776597595026700466914903966204424471702525343448337220900756808064307784050339089635807471014263079797507646552386256515250655295541720907423678464) * (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 : Int) = (150580259684089979880443455822667970809893410242988085417226204251403736743826683805925769973476493715641089078068262054105970554863664128775513362203324208456559 : Int) * 370552368379405776597595026700466914903966204424471702525343448337220900756808064307784050339089635807471014263079797507646552386256515250655295541720907423678464 * 1192604426555 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogP6) / ((1 : Rat) - (q11EdgeS005G017082P04LogY ^ 2))))) + ((q11EdgeS005G017082P04LogUp - q11EdgeS005G017082P04LogDown) / q11EdgeS005G017082P04LogDown)) = N3.frac (150580259684089979880443455822667970809893410242988085417226204251403736743826683805925769973476493715641089078068262054105970554863664128775513362203324208456559) (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G017082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((150580259684089979880443455822667970809893410242988085417226204251403736743826683805925769973476493715641089078068262054105970554863664128775513362203324208456559 : Int) * 1 + (0 : Int) * 1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320) * (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 : Int) = (150580259684089979880443455822667970809893410242988085417226204251403736743826683805925769973476493715641089078068262054105970554863664128775513362203324208456559 : Int) * 1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogP6) / ((1 : Rat) - (q11EdgeS005G017082P04LogY ^ 2))))) + ((q11EdgeS005G017082P04LogUp - q11EdgeS005G017082P04LogDown) / q11EdgeS005G017082P04LogDown)) + ((q11EdgeS005G017082P04LogK : Rat) * L2.hi)) = N3.frac (150580259684089979880443455822667970809893410242988085417226204251403736743826683805925769973476493715641089078068262054105970554863664128775513362203324208456559) (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 : Nat) := by decide +kernel
  have hInt113 : (89361051534 : Int) * 1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 ≤ (150580259682536431156514195352319218767358174342522717197281981009583350025168249154561631901949214025592680169735781908074193341237918434606223664352780738550929 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (150580259682536431156514195352319218767358174342522717197281981009583350025168249154561631901949214025592680169735781908074193341237918434606223664352780738550929 : Int) * 1099511627776 < ((89361051534 : Int)+1) * 1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogP6) / ((1 : Rat) - (q11EdgeS005G017082P04LogY ^ 2))))) + ((q11EdgeS005G017082P04LogK : Rat) * L2.lo))) = N3.frac (89361051534) 1099511627776 := root129_rdn_cert (89361051534 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 : Nat) := by decide +kernel
  have hInt117 : ((89361051536 : Int)-1) * 1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 < (150580259684089979880443455822667970809893410242988085417226204251403736743826683805925769973476493715641089078068262054105970554863664128775513362203324208456559 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (150580259684089979880443455822667970809893410242988085417226204251403736743826683805925769973476493715641089078068262054105970554863664128775513362203324208456559 : Int) * 1099511627776 ≤ (89361051536 : Int) * 1852761841897028882987975133502334574519831022122358512626717241686104503784040321538920251695448179037355071315398987538232761931282576253276477708604537118392320 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogP6) / ((1 : Rat) - (q11EdgeS005G017082P04LogY ^ 2))))) + ((q11EdgeS005G017082P04LogUp - q11EdgeS005G017082P04LogDown) / q11EdgeS005G017082P04LogDown)) + ((q11EdgeS005G017082P04LogK : Rat) * L2.hi))) = N3.frac (89361051536) 1099511627776 := root129_rup_cert (89361051536 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G017082P04LogPositive.lo = N3.frac (44680525767) (549755813888) := by simp only [q11EdgeS005G017082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G017082P04LogPositive.hi = N3.frac (5585065721) (68719476736) := by simp only [q11EdgeS005G017082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (89361051534 : Int) * 549755813888 = (44680525767 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogP6) / ((1 : Rat) - (q11EdgeS005G017082P04LogY ^ 2))))) + ((q11EdgeS005G017082P04LogK : Rat) * L2.lo))) = q11EdgeS005G017082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (89361051536 : Int) * 68719476736 = (5585065721 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P04LogY * q11EdgeS005G017082P04LogP6) / ((1 : Rat) - (q11EdgeS005G017082P04LogY ^ 2))))) + ((q11EdgeS005G017082P04LogUp - q11EdgeS005G017082P04LogDown) / q11EdgeS005G017082P04LogDown)) + ((q11EdgeS005G017082P04LogK : Rat) * L2.hi))) = q11EdgeS005G017082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G017082P04LogValue : QI := ⟨((44680525767 : Rat) / 549755813888), ((5585065721 : Rat) / 68719476736)⟩
theorem q11EdgeS005G017082P04LogValue_exact : logI q11EdgeS005G017082P04LogArgument = q11EdgeS005G017082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082P04LogArgument q11EdgeS005G017082P04LogK q11EdgeS005G017082P04LogPositive q11EdgeS005G017082P04LogValue q11EdgeS005G017082P04LogK_exact q11EdgeS005G017082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P04LogArgument = N3.frac (22378843393010406882959221526148365543628761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20631986582389615662979396202888244025000000 < (22378843393010406882959221526148365543628761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P04LogPositive.lo = N3.frac (44680525767) (549755813888) := by simp only [q11EdgeS005G017082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082P04LogPositive.hi = N3.frac (5585065721) (68719476736) := by simp only [q11EdgeS005G017082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082P04LogValue.lo = N3.frac (44680525767) (549755813888) := by simp only [q11EdgeS005G017082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082P04LogValue.hi = N3.frac (5585065721) (68719476736) := by simp only [q11EdgeS005G017082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (44680525767 : Int) * 549755813888 = (44680525767 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082P04LogPositive.lo = q11EdgeS005G017082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5585065721 : Int) * 68719476736 = (5585065721 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082P04LogPositive.hi = q11EdgeS005G017082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082P04AtanMagnitude : Rat := ((893178646012878548069 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082P04AtanReduced : Rat := ((893178646012878548069 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082P04AtanRatio : Rat := ((-1072829011623485807724 : Rat) / 19475353028712878548069)
def q11EdgeS005G017082P04AtanDown : Rat := ((-30284122993 : Rat) / 549755813888)
def q11EdgeS005G017082P04AtanUp : Rat := ((-60568245985 : Rat) / 1099511627776)
def q11EdgeS005G017082P04AtanIndex : Nat := 1
theorem q11EdgeS005G017082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082P04AtanArgument = q11EdgeS005G017082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082P04AtanArgument = N3.frac (-893178646012878548069) (4645543595675000000000) := by simp only [q11EdgeS005G017082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-893178646012878548069 : Int) * 1 < (0 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G017082P04AtanArgument) = N3.frac (893178646012878548069) (4645543595675000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-893178646012878548069) (4645543595675000000000))
  have hBridge8 : q11EdgeS005G017082P04AtanMagnitude = N3.frac (893178646012878548069) (4645543595675000000000) := by simp only [q11EdgeS005G017082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (893178646012878548069 : Int) * 4645543595675000000000 = (893178646012878548069 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G017082P04AtanArgument) = q11EdgeS005G017082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G017082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082P04AtanMagnitude = q11EdgeS005G017082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G017082P04AtanMagnitude = N3.frac (893178646012878548069) (4645543595675000000000) := by simp only [q11EdgeS005G017082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (893178646012878548069 : Int) * 1 ≤ (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082P04AtanReduced = N3.frac (893178646012878548069) (4645543595675000000000) := by simp only [q11EdgeS005G017082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (893178646012878548069 : Int) * 4645543595675000000000 = (893178646012878548069 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P04AtanMagnitude = q11EdgeS005G017082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082P04AtanIndex_exact : atIdx q11EdgeS005G017082P04AtanReduced = q11EdgeS005G017082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G017082P04AtanReduced = N3.frac (893178646012878548069) (4645543595675000000000) := by simp only [q11EdgeS005G017082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 4645543595675000000000 ≤ (893178646012878548069 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (893178646012878548069 : Int) * 8 < (3 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G017082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G017082P04AtanIndex]
theorem q11EdgeS005G017082P04AtanRatio_exact : (q11EdgeS005G017082P04AtanReduced - (q11EdgeS005G017082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082P04AtanReduced * ((q11EdgeS005G017082P04AtanIndex : Rat) / 4)) = q11EdgeS005G017082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G017082P04AtanReduced = N3.frac (893178646012878548069) (4645543595675000000000) := by simp only [q11EdgeS005G017082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G017082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G017082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G017082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((893178646012878548069 : Int) * 4 - (1 : Int) * 4645543595675000000000) * (4645543595675000000000 : Int) = (-268207252905871451931 : Int) * 4645543595675000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082P04AtanReduced - ((q11EdgeS005G017082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-268207252905871451931) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18582174382700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (893178646012878548069 : Int) * (1 : Int) * (18582174382700000000000 : Int) = (893178646012878548069 : Int) * 4645543595675000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P04AtanReduced * ((q11EdgeS005G017082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (893178646012878548069) (18582174382700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18582174382700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18582174382700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 18582174382700000000000 + (893178646012878548069 : Int) * 1) * (18582174382700000000000 : Int) = (19475353028712878548069 : Int) * 1 * 18582174382700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082P04AtanReduced * ((q11EdgeS005G017082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19475353028712878548069) (18582174382700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (18582174382700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19475353028712878548069 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19475353028712878548069 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-268207252905871451931 : Int) * 18582174382700000000000 * (19475353028712878548069 : Int) = (-1072829011623485807724 : Int) * 4645543595675000000000 * (19475353028712878548069 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082P04AtanReduced - ((q11EdgeS005G017082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P04AtanReduced * ((q11EdgeS005G017082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1072829011623485807724) (19475353028712878548069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082P04AtanRatio = N3.frac (-1072829011623485807724) (19475353028712878548069) := by simp only [q11EdgeS005G017082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (19475353028712878548069 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (19475353028712878548069 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1072829011623485807724 : Int) * 19475353028712878548069 = (-1072829011623485807724 : Int) * 19475353028712878548069 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082P04AtanReduced - ((q11EdgeS005G017082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P04AtanReduced * ((q11EdgeS005G017082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082P04AtanDown_exact : rdn q11EdgeS005G017082P04AtanRatio = q11EdgeS005G017082P04AtanDown := by
  have hBridge1 : q11EdgeS005G017082P04AtanRatio = N3.frac (-1072829011623485807724) (19475353028712878548069) := by simp only [q11EdgeS005G017082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (19475353028712878548069 : Nat) := by decide +kernel
  have hInt3 : (-60568245986 : Int) * 19475353028712878548069 ≤ (-1072829011623485807724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1072829011623485807724 : Int) * 1099511627776 < ((-60568245986 : Int)+1) * 19475353028712878548069 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082P04AtanRatio) = N3.frac (-60568245986) 1099511627776 := root129_rdn_cert (-60568245986 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-60568245986 : Int) * 549755813888 = (-30284122993 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082P04AtanRatio) = q11EdgeS005G017082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082P04AtanUp_exact : rup q11EdgeS005G017082P04AtanRatio = q11EdgeS005G017082P04AtanUp := by
  have hBridge1 : q11EdgeS005G017082P04AtanRatio = N3.frac (-1072829011623485807724) (19475353028712878548069) := by simp only [q11EdgeS005G017082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (19475353028712878548069 : Nat) := by decide +kernel
  have hInt3 : ((-60568245985 : Int)-1) * 19475353028712878548069 < (-1072829011623485807724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1072829011623485807724 : Int) * 1099511627776 ≤ (-60568245985 : Int) * 19475353028712878548069 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082P04AtanRatio) = N3.frac (-60568245985) 1099511627776 := root129_rup_cert (-60568245985 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P04AtanUp = N3.frac (-60568245985) (1099511627776) := by simp only [q11EdgeS005G017082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-60568245985 : Int) * 1099511627776 = (-60568245985 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082P04AtanRatio) = q11EdgeS005G017082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082P04AtanH0 : Rat := ((8728966612826835747396208711975693519121087399554439904783196289310077494049277199159214346871511833972768685672790176677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G017082P04AtanH1 : Rat := ((9619464536228176260043775613561545854268269678298897900671922550813964416771750745206163504679867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G017082P04AtanH2 : Rat := ((19090270365695874958102278117608830746728681574080103338774316725956036837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G017082P04AtanH3 : Rat := ((9021751129747910818225612323279200697695734668415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G017082P04AtanH4 : Rat := ((3316291850991133868939543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G017082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P04AtanP1 : Rat := ((917128105455151278049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G017082P04AtanP2 : Rat := ((841123961815755083457977620199638109246401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G017082P04AtanP3 : Rat := ((771418425553014465054011062845970993037639531150890299403551649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G017082P04AtanP4 : Rat := ((707489519140631815673575782090878466797707093588967802720354821754717940452131452801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G017082P04AtanP5 : Rat := ((648858522318823644454546874672079713056004584716417685804704812298398035604785621910574779753526270865249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G017082P04AtanP6 : Rat := ((595086387282691720574190506625403945140172952826525792817835326514528805264736085414921109689401324059366697121960035410619201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G017082P04AtanH6_exact : hsum (-q11EdgeS005G017082P04AtanDown ^ 2) 6 0 = q11EdgeS005G017082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge8 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (-917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082P04AtanH5_exact : hsum (-q11EdgeS005G017082P04AtanDown ^ 2) 5 1 = q11EdgeS005G017082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge8 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (-917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-917128105455151278049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH6)) = q11EdgeS005G017082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P04AtanDown ^ 2) 5 0 q11EdgeS005G017082P04AtanH6 q11EdgeS005G017082P04AtanH5 q11EdgeS005G017082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8184ca22eb389d32 : q11EdgeS005G017082P04AtanH4 = N3.frac (3316291850991133868939543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanH4_exact : hsum (-q11EdgeS005G017082P04AtanDown ^ 2) 4 2 = q11EdgeS005G017082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge8 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (-917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P04AtanH4 = N3.frac (3316291850991133868939543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8184ca22eb389d32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-917128105455151278049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-917128105455151278049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH5) = N3.frac (-917128105455151278049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-917128105455151278049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316291850991133868939543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH5)) = N3.frac (3316291850991133868939543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316291850991133868939543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316291850991133868939543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH5)) = q11EdgeS005G017082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P04AtanDown ^ 2) 4 1 q11EdgeS005G017082P04AtanH5 q11EdgeS005G017082P04AtanH4 q11EdgeS005G017082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_92435bb733bd61c4 : q11EdgeS005G017082P04AtanH3 = N3.frac (9021751129747910818225612323279200697695734668415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanH3_exact : hsum (-q11EdgeS005G017082P04AtanDown ^ 2) 3 3 = q11EdgeS005G017082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge8 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (-917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P04AtanH3 = N3.frac (9021751129747910818225612323279200697695734668415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_92435bb733bd61c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P04AtanH4 = N3.frac (3316291850991133868939543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8184ca22eb389d32
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-917128105455151278049 : Int) * (3316291850991133868939543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3041464462435855451383939878971498060763991607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH4) = N3.frac (-3041464462435855451383939878971498060763991607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3041464462435855451383939878971498060763991607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9021751129747910818225612323279200697695734668415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH4)) = N3.frac (9021751129747910818225612323279200697695734668415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9021751129747910818225612323279200697695734668415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9021751129747910818225612323279200697695734668415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH4)) = q11EdgeS005G017082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P04AtanDown ^ 2) 3 2 q11EdgeS005G017082P04AtanH4 q11EdgeS005G017082P04AtanH3 q11EdgeS005G017082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_51d2a43a087b7369 : q11EdgeS005G017082P04AtanH2 = N3.frac (19090270365695874958102278117608830746728681574080103338774316725956036837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanH2_exact : hsum (-q11EdgeS005G017082P04AtanDown ^ 2) 2 4 = q11EdgeS005G017082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge8 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (-917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P04AtanH2 = N3.frac (19090270365695874958102278117608830746728681574080103338774316725956036837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_51d2a43a087b7369
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P04AtanH3 = N3.frac (9021751129747910818225612323279200697695734668415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_92435bb733bd61c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-917128105455151278049 : Int) * (9021751129747910818225612323279200697695734668415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-8274101521513572133373026524616761493158499355241638427240084483122335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH3) = N3.frac (-8274101521513572133373026524616761493158499355241638427240084483122335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-8274101521513572133373026524616761493158499355241638427240084483122335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19090270365695874958102278117608830746728681574080103338774316725956036837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH3)) = N3.frac (19090270365695874958102278117608830746728681574080103338774316725956036837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19090270365695874958102278117608830746728681574080103338774316725956036837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19090270365695874958102278117608830746728681574080103338774316725956036837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH3)) = q11EdgeS005G017082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P04AtanDown ^ 2) 2 3 q11EdgeS005G017082P04AtanH3 q11EdgeS005G017082P04AtanH2 q11EdgeS005G017082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e406ccd8c1f2cd28 : q11EdgeS005G017082P04AtanH1 = N3.frac (9619464536228176260043775613561545854268269678298897900671922550813964416771750745206163504679867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanH1_exact : hsum (-q11EdgeS005G017082P04AtanDown ^ 2) 1 5 = q11EdgeS005G017082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge8 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (-917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P04AtanH1 = N3.frac (9619464536228176260043775613561545854268269678298897900671922550813964416771750745206163504679867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e406ccd8c1f2cd28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P04AtanH2 = N3.frac (19090270365695874958102278117608830746728681574080103338774316725956036837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_51d2a43a087b7369
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-917128105455151278049 : Int) * (19090270365695874958102278117608830746728681574080103338774316725956036837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-17508223493117275761888724820613100286901115927406588737581578227690986652623611342747473491013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH2) = N3.frac (-17508223493117275761888724820613100286901115927406588737581578227690986652623611342747473491013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-17508223493117275761888724820613100286901115927406588737581578227690986652623611342747473491013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9619464536228176260043775613561545854268269678298897900671922550813964416771750745206163504679867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH2)) = N3.frac (9619464536228176260043775613561545854268269678298897900671922550813964416771750745206163504679867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9619464536228176260043775613561545854268269678298897900671922550813964416771750745206163504679867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9619464536228176260043775613561545854268269678298897900671922550813964416771750745206163504679867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH2)) = q11EdgeS005G017082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P04AtanDown ^ 2) 1 4 q11EdgeS005G017082P04AtanH2 q11EdgeS005G017082P04AtanH1 q11EdgeS005G017082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5adb76ca6fdd6472 : q11EdgeS005G017082P04AtanH0 = N3.frac (8728966612826835747396208711975693519121087399554439904783196289310077494049277199159214346871511833972768685672790176677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanH0_exact : hsum (-q11EdgeS005G017082P04AtanDown ^ 2) 0 6 = q11EdgeS005G017082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge8 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (-917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P04AtanH0 = N3.frac (8728966612826835747396208711975693519121087399554439904783196289310077494049277199159214346871511833972768685672790176677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5adb76ca6fdd6472
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P04AtanH1 = N3.frac (9619464536228176260043775613561545854268269678298897900671922550813964416771750745206163504679867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e406ccd8c1f2cd28
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-917128105455151278049 : Int) * (9619464536228176260043775613561545854268269678298897900671922550813964416771750745206163504679867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-8822281285603962718791220632154278293395581063977548301017256015453765997944226028013337811767058532509137457649339483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH1) = N3.frac (-8822281285603962718791220632154278293395581063977548301017256015453765997944226028013337811767058532509137457649339483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-8822281285603962718791220632154278293395581063977548301017256015453765997944226028013337811767058532509137457649339483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8728966612826835747396208711975693519121087399554439904783196289310077494049277199159214346871511833972768685672790176677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH1)) = N3.frac (8728966612826835747396208711975693519121087399554439904783196289310077494049277199159214346871511833972768685672790176677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8728966612826835747396208711975693519121087399554439904783196289310077494049277199159214346871511833972768685672790176677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8728966612826835747396208711975693519121087399554439904783196289310077494049277199159214346871511833972768685672790176677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P04AtanDown ^ 2)) * q11EdgeS005G017082P04AtanH1)) = q11EdgeS005G017082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P04AtanDown ^ 2) 0 5 q11EdgeS005G017082P04AtanH1 q11EdgeS005G017082P04AtanH0 q11EdgeS005G017082P04AtanH1_exact hBridge33
theorem q11EdgeS005G017082P04AtanP0_exact : (q11EdgeS005G017082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G017082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_84a5e73699a29153 : q11EdgeS005G017082P04AtanP1 = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanP1_exact : (q11EdgeS005G017082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G017082P04AtanP1 = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_84a5e73699a29153
  have hBridge2 : q11EdgeS005G017082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge10 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (917128105455151278049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P04AtanP0 * (q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (917128105455151278049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (917128105455151278049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P04AtanP0 * (q11EdgeS005G017082P04AtanDown ^ 2)) = q11EdgeS005G017082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P04AtanDown ^ 2) 0 q11EdgeS005G017082P04AtanP0 q11EdgeS005G017082P04AtanP1 q11EdgeS005G017082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_de4a9df357537f79 : q11EdgeS005G017082P04AtanP2 = N3.frac (841123961815755083457977620199638109246401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanP2_exact : (q11EdgeS005G017082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G017082P04AtanP2 = N3.frac (841123961815755083457977620199638109246401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_de4a9df357537f79
  have hBridge2 : q11EdgeS005G017082P04AtanP1 = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_84a5e73699a29153
  have hBridge3 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge10 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (917128105455151278049 : Int) * (917128105455151278049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (841123961815755083457977620199638109246401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P04AtanP1 * (q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (841123961815755083457977620199638109246401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (841123961815755083457977620199638109246401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (841123961815755083457977620199638109246401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P04AtanP1 * (q11EdgeS005G017082P04AtanDown ^ 2)) = q11EdgeS005G017082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P04AtanDown ^ 2) 1 q11EdgeS005G017082P04AtanP1 q11EdgeS005G017082P04AtanP2 q11EdgeS005G017082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9ef10ebf25e26812 : q11EdgeS005G017082P04AtanP3 = N3.frac (771418425553014465054011062845970993037639531150890299403551649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanP3_exact : (q11EdgeS005G017082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G017082P04AtanP3 = N3.frac (771418425553014465054011062845970993037639531150890299403551649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9ef10ebf25e26812
  have hBridge2 : q11EdgeS005G017082P04AtanP2 = N3.frac (841123961815755083457977620199638109246401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_de4a9df357537f79
  have hBridge3 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge10 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (841123961815755083457977620199638109246401 : Int) * (917128105455151278049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (771418425553014465054011062845970993037639531150890299403551649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P04AtanP2 * (q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (771418425553014465054011062845970993037639531150890299403551649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (771418425553014465054011062845970993037639531150890299403551649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (771418425553014465054011062845970993037639531150890299403551649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P04AtanP2 * (q11EdgeS005G017082P04AtanDown ^ 2)) = q11EdgeS005G017082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P04AtanDown ^ 2) 2 q11EdgeS005G017082P04AtanP2 q11EdgeS005G017082P04AtanP3 q11EdgeS005G017082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6cdf0bd3da7cfb9e : q11EdgeS005G017082P04AtanP4 = N3.frac (707489519140631815673575782090878466797707093588967802720354821754717940452131452801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanP4_exact : (q11EdgeS005G017082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G017082P04AtanP4 = N3.frac (707489519140631815673575782090878466797707093588967802720354821754717940452131452801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6cdf0bd3da7cfb9e
  have hBridge2 : q11EdgeS005G017082P04AtanP3 = N3.frac (771418425553014465054011062845970993037639531150890299403551649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9ef10ebf25e26812
  have hBridge3 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge10 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (771418425553014465054011062845970993037639531150890299403551649 : Int) * (917128105455151278049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (707489519140631815673575782090878466797707093588967802720354821754717940452131452801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P04AtanP3 * (q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (707489519140631815673575782090878466797707093588967802720354821754717940452131452801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (707489519140631815673575782090878466797707093588967802720354821754717940452131452801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (707489519140631815673575782090878466797707093588967802720354821754717940452131452801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P04AtanP3 * (q11EdgeS005G017082P04AtanDown ^ 2)) = q11EdgeS005G017082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P04AtanDown ^ 2) 3 q11EdgeS005G017082P04AtanP3 q11EdgeS005G017082P04AtanP4 q11EdgeS005G017082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_88074f17956be67e : q11EdgeS005G017082P04AtanP5 = N3.frac (648858522318823644454546874672079713056004584716417685804704812298398035604785621910574779753526270865249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanP5_exact : (q11EdgeS005G017082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G017082P04AtanP5 = N3.frac (648858522318823644454546874672079713056004584716417685804704812298398035604785621910574779753526270865249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_88074f17956be67e
  have hBridge2 : q11EdgeS005G017082P04AtanP4 = N3.frac (707489519140631815673575782090878466797707093588967802720354821754717940452131452801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6cdf0bd3da7cfb9e
  have hBridge3 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge10 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (707489519140631815673575782090878466797707093588967802720354821754717940452131452801 : Int) * (917128105455151278049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (648858522318823644454546874672079713056004584716417685804704812298398035604785621910574779753526270865249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P04AtanP4 * (q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (648858522318823644454546874672079713056004584716417685804704812298398035604785621910574779753526270865249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (648858522318823644454546874672079713056004584716417685804704812298398035604785621910574779753526270865249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (648858522318823644454546874672079713056004584716417685804704812298398035604785621910574779753526270865249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P04AtanP4 * (q11EdgeS005G017082P04AtanDown ^ 2)) = q11EdgeS005G017082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P04AtanDown ^ 2) 4 q11EdgeS005G017082P04AtanP4 q11EdgeS005G017082P04AtanP5 q11EdgeS005G017082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_10f96655b7dca787 : q11EdgeS005G017082P04AtanP6 = N3.frac (595086387282691720574190506625403945140172952826525792817835326514528805264736085414921109689401324059366697121960035410619201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanP6_exact : (q11EdgeS005G017082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G017082P04AtanP6 = N3.frac (595086387282691720574190506625403945140172952826525792817835326514528805264736085414921109689401324059366697121960035410619201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_10f96655b7dca787
  have hBridge2 : q11EdgeS005G017082P04AtanP5 = N3.frac (648858522318823644454546874672079713056004584716417685804704812298398035604785621910574779753526270865249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_88074f17956be67e
  have hBridge3 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30284122993 : Int) * (-30284122993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (917128105455151278049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P04AtanDown ^ 2) = (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanDown) := pow_two q11EdgeS005G017082P04AtanDown
  have hBridge10 : (q11EdgeS005G017082P04AtanDown ^ 2) = N3.frac (917128105455151278049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (648858522318823644454546874672079713056004584716417685804704812298398035604785621910574779753526270865249 : Int) * (917128105455151278049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (595086387282691720574190506625403945140172952826525792817835326514528805264736085414921109689401324059366697121960035410619201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P04AtanP5 * (q11EdgeS005G017082P04AtanDown ^ 2)) = N3.frac (595086387282691720574190506625403945140172952826525792817835326514528805264736085414921109689401324059366697121960035410619201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (595086387282691720574190506625403945140172952826525792817835326514528805264736085414921109689401324059366697121960035410619201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (595086387282691720574190506625403945140172952826525792817835326514528805264736085414921109689401324059366697121960035410619201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P04AtanP5 * (q11EdgeS005G017082P04AtanDown ^ 2)) = q11EdgeS005G017082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P04AtanDown ^ 2) 5 q11EdgeS005G017082P04AtanP5 q11EdgeS005G017082P04AtanP6 q11EdgeS005G017082P04AtanP5_exact hBridge19
def q11EdgeS005G017082P04AtanSeries : QI := ⟨((-1038629964365852519836499913652374254414984537071196191856709572659979021691193038650882041206048391305146724156692386694884518610940625869676771644034436537 : Rat) / (45045 * 2 ^ 507)), ((-1038629964348686969720625321397940042230801595723882122471504325863852605000146292045406203919469573812474521154403282893573140097671865701940001665455305287 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G017082P04AtanShifted : QI := ⟨((341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G017082P04AtanPositive : QI := ⟨((341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G017082P04AtanValue : QI := ⟨((-208849796607 : Rat) / 1099511627776), ((-208849796605 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_99deb37127e76a60 : q11EdgeS005G017082P04AtanSeries.lo = N3.frac (-1038629964365852519836499913652374254414984537071196191856709572659979021691193038650882041206048391305146724156692386694884518610940625869676771644034436537) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_186b21c3bccbf259 : q11EdgeS005G017082P04AtanSeries.hi = N3.frac (-1038629964348686969720625321397940042230801595723882122471504325863852605000146292045406203919469573812474521154403282893573140097671865701940001665455305287) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanSeries_exact : atser q11EdgeS005G017082P04AtanRatio = q11EdgeS005G017082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082P04AtanRatio q11EdgeS005G017082P04AtanDown q11EdgeS005G017082P04AtanUp q11EdgeS005G017082P04AtanH0 q11EdgeS005G017082P04AtanP6 q11EdgeS005G017082P04AtanSeries
    q11EdgeS005G017082P04AtanDown_exact q11EdgeS005G017082P04AtanUp_exact q11EdgeS005G017082P04AtanH0_exact q11EdgeS005G017082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P04AtanDown = N3.frac (-30284122993) (549755813888) := by simp only [q11EdgeS005G017082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P04AtanUp = N3.frac (-60568245985) (1099511627776) := by simp only [q11EdgeS005G017082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P04AtanH0 = N3.frac (8728966612826835747396208711975693519121087399554439904783196289310077494049277199159214346871511833972768685672790176677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5adb76ca6fdd6472
  have hBridge7 : q11EdgeS005G017082P04AtanP6 = N3.frac (595086387282691720574190506625403945140172952826525792817835326514528805264736085414921109689401324059366697121960035410619201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_10f96655b7dca787
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-30284122993 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-30284122993 : Int) * (8728966612826835747396208711975693519121087399554439904783196289310077494049277199159214346871511833972768685672790176677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-264349098504638505185155864135370014559536008068009191475681525425127597944149536302088203469907029147886322689653734663968468034261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanH0) = N3.frac (-264349098504638505185155864135370014559536008068009191475681525425127597944149536302088203469907029147886322689653734663968468034261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G017082P04AtanDown) = N3.frac (30284122993) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30284122993) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30284122993 : Int) * (595086387282691720574190506625403945140172952826525792817835326514528805264736085414921109689401324059366697121960035410619201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (18021669343929067125971573884056714452932422328690494102582161072186304340078613536390824323225873726350911089329616833605827141371388593 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G017082P04AtanDown) * q11EdgeS005G017082P04AtanP6) = N3.frac (18021669343929067125971573884056714452932422328690494102582161072186304340078613536390824323225873726350911089329616833605827141371388593) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (18021669343929067125971573884056714452932422328690494102582161072186304340078613536390824323225873726350911089329616833605827141371388593 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (18021669343929067125971573884056714452932422328690494102582161072186304340078613536390824323225873726350911089329616833605827141371388593 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G017082P04AtanDown) * q11EdgeS005G017082P04AtanP6) / (13 : Rat)) = N3.frac (18021669343929067125971573884056714452932422328690494102582161072186304340078613536390824323225873726350911089329616833605827141371388593) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-264349098504638505185155864135370014559536008068009191475681525425127597944149536302088203469907029147886322689653734663968468034261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (18021669343929067125971573884056714452932422328690494102582161072186304340078613536390824323225873726350911089329616833605827141371388593 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1038629964365852519836499913652374254414984537071196191856709572659979021691193038650882041206048391305146724156692386694884518610940625869676771644034436537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanH0) - (((-q11EdgeS005G017082P04AtanDown) * q11EdgeS005G017082P04AtanP6) / (13 : Rat))) = N3.frac (-1038629964365852519836499913652374254414984537071196191856709572659979021691193038650882041206048391305146724156692386694884518610940625869676771644034436537) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-264349098504638505185155864135370014559536008068009191475681525425127597944149536302088203469907029147886322689653734663968468034261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (18021669343929067125971573884056714452932422328690494102582161072186304340078613536390824323225873726350911089329616833605827141371388593 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1038629964365852394946331360223939071431977520558165033035022834834854890796816808399792964461256584116734164201387463083070669556695968981294681940311487047 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanH0) + (((-q11EdgeS005G017082P04AtanDown) * q11EdgeS005G017082P04AtanP6) / (13 : Rat))) = N3.frac (-1038629964365852394946331360223939071431977520558165033035022834834854890796816808399792964461256584116734164201387463083070669556695968981294681940311487047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-60568245985 : Int) * 549755813888 - (-30284122993 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G017082P04AtanUp - q11EdgeS005G017082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1038629964365852394946331360223939071431977520558165033035022834834854890796816808399792964461256584116734164201387463083070669556695968981294681940311487047 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1038629964348686969720625321397940042230801595723882122471504325863852605000146292045406203919469573812474521154403282893573140097671865701940001665455305287 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanH0) + (((-q11EdgeS005G017082P04AtanDown) * q11EdgeS005G017082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P04AtanUp - q11EdgeS005G017082P04AtanDown)) = N3.frac (-1038629964348686969720625321397940042230801595723882122471504325863852605000146292045406203919469573812474521154403282893573140097671865701940001665455305287) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G017082P04AtanSeries.lo = N3.frac (-1038629964365852519836499913652374254414984537071196191856709572659979021691193038650882041206048391305146724156692386694884518610940625869676771644034436537) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99deb37127e76a60
  have hBridge53 : q11EdgeS005G017082P04AtanSeries.hi = N3.frac (-1038629964348686969720625321397940042230801595723882122471504325863852605000146292045406203919469573812474521154403282893573140097671865701940001665455305287) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_186b21c3bccbf259
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1038629964365852519836499913652374254414984537071196191856709572659979021691193038650882041206048391305146724156692386694884518610940625869676771644034436537 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1038629964365852519836499913652374254414984537071196191856709572659979021691193038650882041206048391305146724156692386694884518610940625869676771644034436537 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanH0) - (((-q11EdgeS005G017082P04AtanDown) * q11EdgeS005G017082P04AtanP6) / (13 : Rat))) = q11EdgeS005G017082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1038629964348686969720625321397940042230801595723882122471504325863852605000146292045406203919469573812474521154403282893573140097671865701940001665455305287 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1038629964348686969720625321397940042230801595723882122471504325863852605000146292045406203919469573812474521154403282893573140097671865701940001665455305287 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G017082P04AtanDown * q11EdgeS005G017082P04AtanH0) + (((-q11EdgeS005G017082P04AtanDown) * q11EdgeS005G017082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P04AtanUp - q11EdgeS005G017082P04AtanDown)) = q11EdgeS005G017082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_61166a442007a861 : q11EdgeS005G017082P04AtanShifted.lo = N3.frac (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5194a24e16d56811 : q11EdgeS005G017082P04AtanShifted.hi = N3.frac (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanShifted_exact : atanS q11EdgeS005G017082P04AtanReduced = q11EdgeS005G017082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082P04AtanReduced q11EdgeS005G017082P04AtanRatio q11EdgeS005G017082P04AtanIndex q11EdgeS005G017082P04AtanSeries q11EdgeS005G017082P04AtanShifted
    q11EdgeS005G017082P04AtanIndex_exact q11EdgeS005G017082P04AtanRatio_exact q11EdgeS005G017082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P04AtanSeries.lo = N3.frac (-1038629964365852519836499913652374254414984537071196191856709572659979021691193038650882041206048391305146724156692386694884518610940625869676771644034436537) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99deb37127e76a60
  have hBridge9 : q11EdgeS005G017082P04AtanSeries.hi = N3.frac (-1038629964348686969720625321397940042230801595723882122471504325863852605000146292045406203919469573812474521154403282893573140097671865701940001665455305287) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_186b21c3bccbf259
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1038629964365852519836499913652374254414984537071196191856709572659979021691193038650882041206048391305146724156692386694884518610940625869676771644034436537 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G017082P04AtanSeries.lo) = N3.frac (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1038629964348686969720625321397940042230801595723882122471504325863852605000146292045406203919469573812474521154403282893573140097671865701940001665455305287 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G017082P04AtanSeries.hi) = N3.frac (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082P04AtanShifted.lo = N3.frac (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61166a442007a861
  have hBridge21 : q11EdgeS005G017082P04AtanShifted.hi = N3.frac (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5194a24e16d56811
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G017082P04AtanSeries.lo) = q11EdgeS005G017082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G017082P04AtanSeries.hi) = q11EdgeS005G017082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7e4e0bc575273f5d : q11EdgeS005G017082P04AtanPositive.lo = N3.frac (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f4ec0652b62ce3d : q11EdgeS005G017082P04AtanPositive.hi = N3.frac (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P04AtanPositive_exact : atanP q11EdgeS005G017082P04AtanMagnitude = q11EdgeS005G017082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082P04AtanMagnitude q11EdgeS005G017082P04AtanReduced q11EdgeS005G017082P04AtanShifted q11EdgeS005G017082P04AtanPositive
    q11EdgeS005G017082P04AtanReduced_exact q11EdgeS005G017082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P04AtanMagnitude = N3.frac (893178646012878548069) (4645543595675000000000) := by simp only [q11EdgeS005G017082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (893178646012878548069 : Int) * 1 ≤ (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P04AtanShifted.lo = N3.frac (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61166a442007a861
  have hBridge10 : q11EdgeS005G017082P04AtanShifted.hi = N3.frac (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5194a24e16d56811
  have hBridge11 : q11EdgeS005G017082P04AtanPositive.lo = N3.frac (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e4e0bc575273f5d
  have hBridge12 : q11EdgeS005G017082P04AtanPositive.hi = N3.frac (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f4ec0652b62ce3d
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G017082P04AtanShifted.lo = q11EdgeS005G017082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G017082P04AtanShifted.hi = q11EdgeS005G017082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G017082P04AtanValue_exact : atanI q11EdgeS005G017082P04AtanArgument = q11EdgeS005G017082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082P04AtanArgument q11EdgeS005G017082P04AtanMagnitude q11EdgeS005G017082P04AtanPositive q11EdgeS005G017082P04AtanValue
    q11EdgeS005G017082P04AtanMagnitude_exact q11EdgeS005G017082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P04AtanArgument = N3.frac (-893178646012878548069) (4645543595675000000000) := by simp only [q11EdgeS005G017082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-893178646012878548069 : Int) * 1 < (0 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P04AtanPositive.lo = N3.frac (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e4e0bc575273f5d
  have hBridge10 : q11EdgeS005G017082P04AtanPositive.hi = N3.frac (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f4ec0652b62ce3d
  have hBridge11 : (-q11EdgeS005G017082P04AtanPositive.hi) = N3.frac (-341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-208849796607 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 216035831256922666332723858742166726229743739046156162223716721614588902753209150299314341149563406676909868981742729179970294786742152140219073898583823251024591481470976 rfl
  have hInt14 : (-341891819673472690443478612445809056471738929412910575805332437603232231918685213786099184647525627700074082132021458166465915024152901998722471289820216628363276119443049 : Int) * 1099511627776 < ((-208849796607 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1583889460890070870468351945623057929673559983659042244054052561538369432928536031887171270530372540086538503656513415822595517238519170248540490618792176748975408518529023 rfl
  have hBridge15 : (rdn (-q11EdgeS005G017082P04AtanPositive.hi)) = N3.frac (-208849796607) 1099511627776 := root129_rdn_cert (-208849796607 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G017082P04AtanPositive.lo) = N3.frac (-341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-208849796605 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 216048930898338349997675328926527696077713153947397370010879249011756067373170870484682678497869200820310248590464185807189296129567608810243245964086506187002546673942527 rfl
  have hInt19 : (-341891819671835656012629369137055019560625434673370908145479980663257166766300540602419244797434146470692546626979657275774160556282246778902355346218308938534182283377047 : Int) * 1099511627776 ≤ (-208849796605 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1583876361248655186803400475438696959825590568757801036266890034141202268308574311701802933182066745943138124047791959195376515895693713578516318553289493812997453326057472 rfl
  have hBridge20 : (rup (-q11EdgeS005G017082P04AtanPositive.lo)) = N3.frac (-208849796605) 1099511627776 := root129_rup_cert (-208849796605 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G017082P04AtanValue.lo = N3.frac (-208849796607) (1099511627776) := by simp only [q11EdgeS005G017082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G017082P04AtanValue.hi = N3.frac (-208849796605) (1099511627776) := by simp only [q11EdgeS005G017082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-208849796607 : Int) * 1099511627776 = (-208849796607 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G017082P04AtanPositive.hi)) = q11EdgeS005G017082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-208849796605 : Int) * 1099511627776 = (-208849796605 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G017082P04AtanPositive.lo)) = q11EdgeS005G017082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G017082P04 : EV := ⟨⟨((-6179372029 : Rat) / 1099511627776), ((-3089686013 : Rat) / 549755813888)⟩, ⟨((44680525767 : Rat) / 1099511627776), ((5585065721 : Rat) / 137438953472)⟩, ⟨((-208849796607 : Rat) / 1099511627776), ((-208849796605 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G017082P04AtU_exact : edge q11EdgeS005G017082P04U q11EdgeS005G017082Y = q11EdgeS005G017082P04 := by
  refine q11Edge082_exact q11EdgeS005G017082P04U q11EdgeS005G017082Y q11EdgeS005G017082P04LogArgument q11EdgeS005G017082P04AtanArgument q11EdgeS005G017082P04LogValue q11EdgeS005G017082P04AtanValue q11EdgeS005G017082P04
    q11EdgeS005G017082P04LogArgument_exact q11EdgeS005G017082P04AtanArgument_exact q11EdgeS005G017082P04LogValue_exact q11EdgeS005G017082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P04U = N3.frac (-893178646012878548069) (4542244663422437845000) := by simp only [q11EdgeS005G017082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (4542244663422437845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-893178646012878548069 : Int) * 1 < (0 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G017082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082P04LogValue.lo = N3.frac (44680525767) (549755813888) := by simp only [q11EdgeS005G017082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082P04LogValue.hi = N3.frac (5585065721) (68719476736) := by simp only [q11EdgeS005G017082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (44680525767 : Int) * (1099511627776 : Int) = (44680525767 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.lo) = N3.frac (44680525767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (5585065721 : Int) * (137438953472 : Int) = (5585065721 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.hi) = N3.frac (5585065721) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082P04AtanValue.lo = N3.frac (-208849796607) (1099511627776) := by simp only [q11EdgeS005G017082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082P04AtanValue.hi = N3.frac (-208849796605) (1099511627776) := by simp only [q11EdgeS005G017082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((5585065721 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-131853887751 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.hi) - (1 : Rat)) = N3.frac (-131853887751) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (624281352954556735259766947840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-893178646012878548069 : Int) * (-131853887751 : Int) * (624281352954556735259766947840000 : Int) = (117769076932972251777485783802819 : Int) * 4542244663422437845000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.hi) - (1 : Rat))) = N3.frac (117769076932972251777485783802819) (624281352954556735259766947840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (-208849796607 : Int) * (15607033823863918381494173696 : Int) = (-3031940109642734983983515625 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082P04AtanValue.lo) = N3.frac (-3031940109642734983983515625) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (624281352954556735259766947840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (624281352954556735259766947840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((117769076932972251777485783802819 : Int) * 15607033823863918381494173696 + (-3031940109642734983983515625 : Int) * 624281352954556735259766947840000) * (624281352954556735259766947840000 : Int) = (-3508527452737147581854841197181 : Int) * 624281352954556735259766947840000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P04AtanValue.lo)) = N3.frac (-3508527452737147581854841197181) (624281352954556735259766947840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((44680525767 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1054831102009 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1054831102009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-893178646012878548069 : Int) * (-1054831102009 : Int) * (4994250823636453882078135582720000 : Int) = (942152615464671192865899148970621 : Int) * 4542244663422437845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.lo) - (1 : Rat))) = N3.frac (942152615464671192865899148970621) (4994250823636453882078135582720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (-208849796605 : Int) * (15607033823863918381494173696 : Int) = (-3031940109613700336510546875 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082P04AtanValue.hi) = N3.frac (-3031940109613700336510546875) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((942152615464671192865899148970621 : Int) * 15607033823863918381494173696 + (-3031940109613700336510546875 : Int) * 4994250823636453882078135582720000) * (4994250823636453882078135582720000 : Int) = (-28068219611712914817475851029379 : Int) * 4994250823636453882078135582720000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P04AtanValue.hi)) = N3.frac (-28068219611712914817475851029379) (4994250823636453882078135582720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (624281352954556735259766947840000 : Nat) := by decide +kernel
  have hInt79 : (-6179372029 : Int) * 624281352954556735259766947840000 ≤ (-3508527452737147581854841197181 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-3508527452737147581854841197181 : Int) * 1099511627776 < ((-6179372029 : Int)+1) * 624281352954556735259766947840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P04AtanValue.lo))) = N3.frac (-6179372029) 1099511627776 := root129_rdn_cert (-6179372029 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4994250823636453882078135582720000 : Nat) := by decide +kernel
  have hInt83 : ((-6179372026 : Int)-1) * 4994250823636453882078135582720000 < (-28068219611712914817475851029379 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-28068219611712914817475851029379 : Int) * 1099511627776 ≤ (-6179372026 : Int) * 4994250823636453882078135582720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P04AtanValue.hi))) = N3.frac (-6179372026) 1099511627776 := root129_rup_cert (-6179372026 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082P04.g.lo = N3.frac (-6179372029) (1099511627776) := by simp only [q11EdgeS005G017082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-6179372029 : Int) * 1099511627776 = (-6179372029 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P04AtanValue.lo))) = q11EdgeS005G017082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082P04.g.hi = N3.frac (-3089686013) (549755813888) := by simp only [q11EdgeS005G017082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-6179372026 : Int) * 549755813888 = (-3089686013 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P04AtanValue.hi))) = q11EdgeS005G017082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082P04.l.lo = N3.frac (44680525767) (1099511627776) := by simp only [q11EdgeS005G017082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (44680525767 : Int) * 1099511627776 = (44680525767 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.lo) = q11EdgeS005G017082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082P04.l.hi = N3.frac (5585065721) (137438953472) := by simp only [q11EdgeS005G017082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (5585065721 : Int) * 137438953472 = (5585065721 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P04LogValue.hi) = q11EdgeS005G017082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082P04.a.lo = N3.frac (-208849796607) (1099511627776) := by simp only [q11EdgeS005G017082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-208849796607 : Int) * 1099511627776 = (-208849796607 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082P04AtanValue.lo = q11EdgeS005G017082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082P04.a.hi = N3.frac (-208849796605) (1099511627776) := by simp only [q11EdgeS005G017082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-208849796605 : Int) * 1099511627776 = (-208849796605 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082P04AtanValue.hi = q11EdgeS005G017082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082P04_exact : edge (q11EdgeS005G017082X - pinnedEdge 4) q11EdgeS005G017082Y = q11EdgeS005G017082P04 := by
  rw [q11EdgeS005G017082P04U_exact]
  exact q11EdgeS005G017082P04AtU_exact

end Li2Lean.P0.Q11Data
end
