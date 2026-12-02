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

def q11EdgeS005G017082F00U : Rat := ((4784627183265168758181 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082F00LogArgument : Rat := ((44473732582156990664726271938561253654428761 : Rat) / 20631986582389615662979396202888244025000000)
def q11EdgeS005G017082F00AtanArgument : Rat := ((4784627183265168758181 : Rat) / 4645543595675000000000)
theorem q11EdgeS005G017082F00U_exact : q11EdgeS005G017082X + frequencyEdge 0 = q11EdgeS005G017082F00U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 2 + (1 : Int) * 4542244663422437845000) * (4542244663422437845000 : Int) = (4784627183265168758181 : Int) * 4542244663422437845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X + frequencyEdge 0) = N3.frac (4784627183265168758181) (4542244663422437845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082F00U = N3.frac (4784627183265168758181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4784627183265168758181 : Int) * 4542244663422437845000 = (4784627183265168758181 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X + frequencyEdge 0) = q11EdgeS005G017082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082F00LogArgument_exact : q11EdgeS005G017082F00U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082F00LogArgument := by
  have hBridge1 : q11EdgeS005G017082F00U = N3.frac (4784627183265168758181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4784627183265168758181 : Int) * (4784627183265168758181 : Int) * (20631986582389615662979396202888244025000000 : Int) = (22892657282839982786020646938561253654428761 : Int) * 4542244663422437845000 * 4542244663422437845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F00U * q11EdgeS005G017082F00U) = N3.frac (22892657282839982786020646938561253654428761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00U ^ 2) = (q11EdgeS005G017082F00U * q11EdgeS005G017082F00U) := pow_two q11EdgeS005G017082F00U
  have hBridge8 : (q11EdgeS005G017082F00U ^ 2) = N3.frac (22892657282839982786020646938561253654428761) (20631986582389615662979396202888244025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((22892657282839982786020646938561253654428761 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 20631986582389615662979396202888244025000000) * (20631986582389615662979396202888244025000000 : Int) = (44473732582156990664726271938561253654428761 : Int) * 20631986582389615662979396202888244025000000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082F00U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (44473732582156990664726271938561253654428761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082F00LogArgument = N3.frac (44473732582156990664726271938561253654428761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44473732582156990664726271938561253654428761 : Int) * 20631986582389615662979396202888244025000000 = (44473732582156990664726271938561253654428761 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082F00U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082F00AtanArgument_exact : q11EdgeS005G017082F00U / q11EdgeS005G017082Y = q11EdgeS005G017082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G017082F00U = N3.frac (4784627183265168758181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4784627183265168758181 : Int) * 908448932684487569 * (4645543595675000000000 : Int) = (4784627183265168758181 : Int) * 4542244663422437845000 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F00U / q11EdgeS005G017082Y) = N3.frac (4784627183265168758181) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082F00AtanArgument = N3.frac (4784627183265168758181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4784627183265168758181 : Int) * 4645543595675000000000 = (4784627183265168758181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082F00U / q11EdgeS005G017082Y) = q11EdgeS005G017082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082F00LogK : Int := 1
def q11EdgeS005G017082F00LogDown : Rat := ((1185038239275 : Rat) / 1099511627776)
def q11EdgeS005G017082F00LogUp : Rat := ((296259559819 : Rat) / 274877906944)
def q11EdgeS005G017082F00LogY : Rat := ((85526611499 : Rat) / 2284549867051)
theorem q11EdgeS005G017082F00LogK_exact : logRed q11EdgeS005G017082F00LogArgument = q11EdgeS005G017082F00LogK := by
  have hBridge1 : q11EdgeS005G017082F00LogArgument = N3.frac (44473732582156990664726271938561253654428761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20631986582389615662979396202888244025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-9275669293254822435785577865953580524507159 : Int) * 44473732582156990664726271938561253654428761 + (19994373010151562242952958026905485895009008 : Int) * 20631986582389615662979396202888244025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082F00LogArgument.num = (44473732582156990664726271938561253654428761 : Int) ∧ q11EdgeS005G017082F00LogArgument.den = (20631986582389615662979396202888244025000000 : Nat) := N3.canonical hInt2 (-9275669293254822435785577865953580524507159) (19994373010151562242952958026905485895009008) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 44473732582156990664726271938561253654428761 := by decide +kernel
  have hInt6 : (44473732582156990664726271938561253654428761 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 44473732582156990664726271938561253654428761 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (44473732582156990664726271938561253654428761 : Int) * 1 * (41263973164779231325958792405776488050000000 : Int) = (44473732582156990664726271938561253654428761 : Int) * 20631986582389615662979396202888244025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082F00LogArgument / pow2z (1 : Int)) = N3.frac (44473732582156990664726271938561253654428761) (41263973164779231325958792405776488050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (44473732582156990664726271938561253654428761 : Int) * 3 ≤ (4 : Int) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082F00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (41263973164779231325958792405776488050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 41263973164779231325958792405776488050000000 ≤ (44473732582156990664726271938561253654428761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G017082F00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082F00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 44473732582156990664726271938561253654428761 : Int) - (Nat.log2 20631986582389615662979396202888244025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G017082F00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G017082F00LogDown_exact : rdn (q11EdgeS005G017082F00LogArgument / pow2z q11EdgeS005G017082F00LogK) = q11EdgeS005G017082F00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G017082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G017082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F00LogArgument = N3.frac (44473732582156990664726271938561253654428761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41263973164779231325958792405776488050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44473732582156990664726271938561253654428761 : Int) * 1 * (41263973164779231325958792405776488050000000 : Int) = (44473732582156990664726271938561253654428761 : Int) * 20631986582389615662979396202888244025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F00LogArgument / pow2z q11EdgeS005G017082F00LogK) = N3.frac (44473732582156990664726271938561253654428761) (41263973164779231325958792405776488050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (41263973164779231325958792405776488050000000 : Nat) := by decide +kernel
  have hInt17 : (1185038239275 : Int) * 41263973164779231325958792405776488050000000 ≤ (44473732582156990664726271938561253654428761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (44473732582156990664726271938561253654428761 : Int) * 1099511627776 < ((1185038239275 : Int)+1) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082F00LogArgument / pow2z q11EdgeS005G017082F00LogK)) = N3.frac (1185038239275) 1099511627776 := root129_rdn_cert (1185038239275 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082F00LogDown = N3.frac (1185038239275) (1099511627776) := by simp only [q11EdgeS005G017082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1185038239275 : Int) * 1099511627776 = (1185038239275 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082F00LogArgument / pow2z q11EdgeS005G017082F00LogK)) = q11EdgeS005G017082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082F00LogUp_exact : rup (q11EdgeS005G017082F00LogArgument / pow2z q11EdgeS005G017082F00LogK) = q11EdgeS005G017082F00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G017082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G017082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F00LogArgument = N3.frac (44473732582156990664726271938561253654428761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41263973164779231325958792405776488050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44473732582156990664726271938561253654428761 : Int) * 1 * (41263973164779231325958792405776488050000000 : Int) = (44473732582156990664726271938561253654428761 : Int) * 20631986582389615662979396202888244025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F00LogArgument / pow2z q11EdgeS005G017082F00LogK) = N3.frac (44473732582156990664726271938561253654428761) (41263973164779231325958792405776488050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (41263973164779231325958792405776488050000000 : Nat) := by decide +kernel
  have hInt17 : ((1185038239276 : Int)-1) * 41263973164779231325958792405776488050000000 < (44473732582156990664726271938561253654428761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (44473732582156990664726271938561253654428761 : Int) * 1099511627776 ≤ (1185038239276 : Int) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082F00LogArgument / pow2z q11EdgeS005G017082F00LogK)) = N3.frac (1185038239276) 1099511627776 := root129_rup_cert (1185038239276 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082F00LogUp = N3.frac (296259559819) (274877906944) := by simp only [q11EdgeS005G017082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1185038239276 : Int) * 274877906944 = (296259559819 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082F00LogArgument / pow2z q11EdgeS005G017082F00LogK)) = q11EdgeS005G017082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082F00LogY_exact : logCoordinate q11EdgeS005G017082F00LogDown = q11EdgeS005G017082F00LogY := by
  have hBridge1 : q11EdgeS005G017082F00LogDown = N3.frac (1185038239275) (1099511627776) := by simp only [q11EdgeS005G017082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1185038239275 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (85526611499 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082F00LogDown - (1 : Rat)) = N3.frac (85526611499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1185038239275 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2284549867051 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082F00LogDown + (1 : Rat)) = N3.frac (2284549867051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (85526611499 : Int) * 1099511627776 * (2284549867051 : Int) = (85526611499 : Int) * 1099511627776 * (2284549867051 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082F00LogDown - (1 : Rat)) / (q11EdgeS005G017082F00LogDown + (1 : Rat))) = N3.frac (85526611499) (2284549867051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082F00LogDown = ((q11EdgeS005G017082F00LogDown - (1 : Rat)) / (q11EdgeS005G017082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082F00LogDown = N3.frac (85526611499) (2284549867051) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (85526611499 : Int) * 2284549867051 = (85526611499 : Int) * 2284549867051 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082F00LogDown = q11EdgeS005G017082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082F00LogH0 : Rat := ((1917849998482966652395052342779694071666470285394898344314353065126635727996142002273780631413644262841166037665261997515693844 : Rat) / 1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495)
def q11EdgeS005G017082F00LogH1 : Rat := ((122533404312086931493105335826266782510285700722848682561486136031972527343721813043714953927012685349 : Rat) / 367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495)
def q11EdgeS005G017082F00LogH2 : Rat := ((14088802223331196791456519810438722352648627930213970449962731009257412161184 : Rat) / 70373484027031450739133826314780558223985712536143735019784749848105089951495)
def q11EdgeS005G017082F00LogH3 : Rat := ((2699674858387286184169858571020293468346542442386239 : Rat) / 18877122913788272858132020624882560340222690110208293)
def q11EdgeS005G017082F00LogH4 : Rat := ((57476682256940667441045620 : Rat) / 516697641409231435768223499)
def q11EdgeS005G017082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082F00LogP1 : Rat := ((7314801274500879027001 : Rat) / 5219168095042741775436601)
def q11EdgeS005G017082F00LogP2 : Rat := ((53506317685439684165904470198237468487054001 : Rat) / 27239715604312082046366552128257662828604170433201)
def q11EdgeS005G017082F00LogP3 : Rat := ((391388080799303125327605073358253444335647043822534281585824081001 : Rat) / 142168654600063536846735002656122339846435782901300474787443939087080989801)
def q11EdgeS005G017082F00LogP4 : Rat := ((2862926032255195520549090977742764941550552292459003399022253706724668112240535890108001 : Rat) / 742002106203803137192375838227223669762238569901669534502989254835665318912646131417210284003106401)
def q11EdgeS005G017082F00LogP5 : Rat := ((20941734989542048892243399737594325028923339295474033924439347380485242866014664298068420787101389001685135001 : Rat) / 3872633719153405388692203771529264450946164656122716907604425254191849224558026061804654927681136855698908395298642032783001)
def q11EdgeS005G017082F00LogP6 : Rat := ((153184629791761831758826927478369078373369073367814189153344980909635663124900364292161801776871486284263999946476444442666209162001 : Rat) / 20211926350792167056035687497627572045161175221783618384278575140971722939659725594744752308706971202073924192381322737039447597419631062721866019601)
theorem q11EdgeS005G017082F00LogH6_exact : hsum (q11EdgeS005G017082F00LogY ^ 2) 6 0 = q11EdgeS005G017082F00LogH6 := by
  have hBridge1 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge8 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082F00LogH5_exact : hsum (q11EdgeS005G017082F00LogY ^ 2) 5 1 = q11EdgeS005G017082F00LogH5 := by
  have hBridge1 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge8 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7314801274500879027001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5219168095042741775436601 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH6)) = q11EdgeS005G017082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F00LogY ^ 2) 5 0 q11EdgeS005G017082F00LogH6 q11EdgeS005G017082F00LogH5 q11EdgeS005G017082F00LogH6_exact hBridge32
theorem q11EdgeS005G017082F00LogH4_exact : hsum (q11EdgeS005G017082F00LogY ^ 2) 4 2 = q11EdgeS005G017082F00LogH4 := by
  have hBridge1 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge8 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F00LogH4 = N3.frac (57476682256940667441045620) (516697641409231435768223499) := by simp only [q11EdgeS005G017082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57410849045470159529802611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7314801274500879027001 : Int) * (1 : Int) * (57410849045470159529802611 : Int) = (7314801274500879027001 : Int) * 5219168095042741775436601 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH5) = N3.frac (7314801274500879027001) (57410849045470159529802611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57410849045470159529802611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (516697641409231435768223499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 57410849045470159529802611 + (7314801274500879027001 : Int) * 9) * (516697641409231435768223499 : Int) = (57476682256940667441045620 : Int) * 9 * 57410849045470159529802611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH5)) = N3.frac (57476682256940667441045620) (516697641409231435768223499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (516697641409231435768223499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (516697641409231435768223499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57476682256940667441045620 : Int) * 516697641409231435768223499 = (57476682256940667441045620 : Int) * 516697641409231435768223499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH5)) = q11EdgeS005G017082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F00LogY ^ 2) 4 1 q11EdgeS005G017082F00LogH5 q11EdgeS005G017082F00LogH4 q11EdgeS005G017082F00LogH5_exact hBridge32
theorem q11EdgeS005G017082F00LogH3_exact : hsum (q11EdgeS005G017082F00LogY ^ 2) 3 3 = q11EdgeS005G017082F00LogH3 := by
  have hBridge1 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge8 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F00LogH3 = N3.frac (2699674858387286184169858571020293468346542442386239) (18877122913788272858132020624882560340222690110208293) := by simp only [q11EdgeS005G017082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F00LogH4 = N3.frac (57476682256940667441045620) (516697641409231435768223499) := by simp only [q11EdgeS005G017082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (516697641409231435768223499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2696731844826896122590288660697508620031812872886899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7314801274500879027001 : Int) * (57476682256940667441045620 : Int) * (2696731844826896122590288660697508620031812872886899 : Int) = (420430508627151654224272903254978330675652785620 : Int) * 5219168095042741775436601 * 516697641409231435768223499 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH4) = N3.frac (420430508627151654224272903254978330675652785620) (2696731844826896122590288660697508620031812872886899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2696731844826896122590288660697508620031812872886899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18877122913788272858132020624882560340222690110208293 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2696731844826896122590288660697508620031812872886899 + (420430508627151654224272903254978330675652785620 : Int) * 7) * (18877122913788272858132020624882560340222690110208293 : Int) = (2699674858387286184169858571020293468346542442386239 : Int) * 7 * 2696731844826896122590288660697508620031812872886899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH4)) = N3.frac (2699674858387286184169858571020293468346542442386239) (18877122913788272858132020624882560340222690110208293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18877122913788272858132020624882560340222690110208293 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18877122913788272858132020624882560340222690110208293 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2699674858387286184169858571020293468346542442386239 : Int) * 18877122913788272858132020624882560340222690110208293 = (2699674858387286184169858571020293468346542442386239 : Int) * 18877122913788272858132020624882560340222690110208293 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH4)) = q11EdgeS005G017082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F00LogY ^ 2) 3 2 q11EdgeS005G017082F00LogH4 q11EdgeS005G017082F00LogH3 q11EdgeS005G017082F00LogH4_exact hBridge32
theorem q11EdgeS005G017082F00LogH2_exact : hsum (q11EdgeS005G017082F00LogY ^ 2) 2 4 = q11EdgeS005G017082F00LogH2 := by
  have hBridge1 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge8 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F00LogH2 = N3.frac (14088802223331196791456519810438722352648627930213970449962731009257412161184) (70373484027031450739133826314780558223985712536143735019784749848105089951495) := by simp only [q11EdgeS005G017082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F00LogH3 = N3.frac (2699674858387286184169858571020293468346542442386239) (18877122913788272858132020624882560340222690110208293) := by simp only [q11EdgeS005G017082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18877122913788272858132020624882560340222690110208293 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14074696805406290147826765262956111644797142507228747003956949969621017990299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7314801274500879027001 : Int) * (2699674858387286184169858571020293468346542442386239 : Int) * (14074696805406290147826765262956111644797142507228747003956949969621017990299 : Int) = (2821083584981328725950909496522141570297084597044689201156207927278834177 : Int) * 5219168095042741775436601 * 18877122913788272858132020624882560340222690110208293 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH3) = N3.frac (2821083584981328725950909496522141570297084597044689201156207927278834177) (14074696805406290147826765262956111644797142507228747003956949969621017990299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14074696805406290147826765262956111644797142507228747003956949969621017990299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (70373484027031450739133826314780558223985712536143735019784749848105089951495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14074696805406290147826765262956111644797142507228747003956949969621017990299 + (2821083584981328725950909496522141570297084597044689201156207927278834177 : Int) * 5) * (70373484027031450739133826314780558223985712536143735019784749848105089951495 : Int) = (14088802223331196791456519810438722352648627930213970449962731009257412161184 : Int) * 5 * 14074696805406290147826765262956111644797142507228747003956949969621017990299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH3)) = N3.frac (14088802223331196791456519810438722352648627930213970449962731009257412161184) (70373484027031450739133826314780558223985712536143735019784749848105089951495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70373484027031450739133826314780558223985712536143735019784749848105089951495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70373484027031450739133826314780558223985712536143735019784749848105089951495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14088802223331196791456519810438722352648627930213970449962731009257412161184 : Int) * 70373484027031450739133826314780558223985712536143735019784749848105089951495 = (14088802223331196791456519810438722352648627930213970449962731009257412161184 : Int) * 70373484027031450739133826314780558223985712536143735019784749848105089951495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH3)) = q11EdgeS005G017082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F00LogY ^ 2) 2 3 q11EdgeS005G017082F00LogH3 q11EdgeS005G017082F00LogH2 q11EdgeS005G017082F00LogH3_exact hBridge32
theorem q11EdgeS005G017082F00LogH1_exact : hsum (q11EdgeS005G017082F00LogY ^ 2) 1 5 = q11EdgeS005G017082F00LogH1 := by
  have hBridge1 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge8 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F00LogH1 = N3.frac (122533404312086931493105335826266782510285700722848682561486136031972527343721813043714953927012685349) (367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495) := by simp only [q11EdgeS005G017082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F00LogH2 = N3.frac (14088802223331196791456519810438722352648627930213970449962731009257412161184) (70373484027031450739133826314780558223985712536143735019784749848105089951495) := by simp only [q11EdgeS005G017082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70373484027031450739133826314780558223985712536143735019784749848105089951495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7314801274500879027001 : Int) * (14088802223331196791456519810438722352648627930213970449962731009257412161184 : Int) * (367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 : Int) = (103056788459413856363322518774876999516336689073209368492908984087749723135201359875257066500129184 : Int) * 5219168095042741775436601 * 70373484027031450739133826314780558223985712536143735019784749848105089951495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH2) = N3.frac (103056788459413856363322518774876999516336689073209368492908984087749723135201359875257066500129184) (367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 + (103056788459413856363322518774876999516336689073209368492908984087749723135201359875257066500129184 : Int) * 3) * (367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 : Int) = (122533404312086931493105335826266782510285700722848682561486136031972527343721813043714953927012685349 : Int) * 3 * 367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH2)) = N3.frac (122533404312086931493105335826266782510285700722848682561486136031972527343721813043714953927012685349) (367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (122533404312086931493105335826266782510285700722848682561486136031972527343721813043714953927012685349 : Int) * 367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 = (122533404312086931493105335826266782510285700722848682561486136031972527343721813043714953927012685349 : Int) * 367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH2)) = q11EdgeS005G017082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F00LogY ^ 2) 1 4 q11EdgeS005G017082F00LogH2 q11EdgeS005G017082F00LogH1 q11EdgeS005G017082F00LogH2_exact hBridge32
theorem q11EdgeS005G017082F00LogH0_exact : hsum (q11EdgeS005G017082F00LogY ^ 2) 0 6 = q11EdgeS005G017082F00LogH0 := by
  have hBridge1 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge8 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F00LogH0 = N3.frac (1917849998482966652395052342779694071666470285394898344314353065126635727996142002273780631413644262841166037665261997515693844) (1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495) := by simp only [q11EdgeS005G017082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F00LogH1 = N3.frac (122533404312086931493105335826266782510285700722848682561486136031972527343721813043714953927012685349) (367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495) := by simp only [q11EdgeS005G017082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7314801274500879027001 : Int) * (122533404312086931493105335826266782510285700722848682561486136031972527343721813043714953927012685349 : Int) * (1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 : Int) = (896307502030984992411475872708168448118780614153475050162564301670361839919101680476442211481519270206381992434191288108349 : Int) * 5219168095042741775436601 * 367291042570882552910226039922475716532308092101326419578979681143654332861759835051519090581537668495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH1) = N3.frac (896307502030984992411475872708168448118780614153475050162564301670361839919101680476442211481519270206381992434191288108349) (1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 + (896307502030984992411475872708168448118780614153475050162564301670361839919101680476442211481519270206381992434191288108349 : Int) * 1) * (1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 : Int) = (1917849998482966652395052342779694071666470285394898344314353065126635727996142002273780631413644262841166037665261997515693844 : Int) * 1 * 1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH1)) = N3.frac (1917849998482966652395052342779694071666470285394898344314353065126635727996142002273780631413644262841166037665261997515693844) (1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1917849998482966652395052342779694071666470285394898344314353065126635727996142002273780631413644262841166037665261997515693844 : Int) * 1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 = (1917849998482966652395052342779694071666470285394898344314353065126635727996142002273780631413644262841166037665261997515693844 : Int) * 1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082F00LogY ^ 2) * q11EdgeS005G017082F00LogH1)) = q11EdgeS005G017082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F00LogY ^ 2) 0 5 q11EdgeS005G017082F00LogH1 q11EdgeS005G017082F00LogH0 q11EdgeS005G017082F00LogH1_exact hBridge32
theorem q11EdgeS005G017082F00LogP0_exact : (q11EdgeS005G017082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082F00LogP0 := by
  have hBridge1 : q11EdgeS005G017082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082F00LogP1_exact : (q11EdgeS005G017082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082F00LogP1 := by
  have hBridge1 : q11EdgeS005G017082F00LogP1 = N3.frac (7314801274500879027001) (5219168095042741775436601) := by simp only [q11EdgeS005G017082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge10 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7314801274500879027001 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 1 * 5219168095042741775436601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F00LogP0 * (q11EdgeS005G017082F00LogY ^ 2)) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7314801274500879027001 : Int) * 5219168095042741775436601 = (7314801274500879027001 : Int) * 5219168095042741775436601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F00LogP0 * (q11EdgeS005G017082F00LogY ^ 2)) = q11EdgeS005G017082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F00LogY ^ 2) 0 q11EdgeS005G017082F00LogP0 q11EdgeS005G017082F00LogP1 q11EdgeS005G017082F00LogP0_exact hBridge19
theorem q11EdgeS005G017082F00LogP2_exact : (q11EdgeS005G017082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082F00LogP2 := by
  have hBridge1 : q11EdgeS005G017082F00LogP2 = N3.frac (53506317685439684165904470198237468487054001) (27239715604312082046366552128257662828604170433201) := by simp only [q11EdgeS005G017082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F00LogP1 = N3.frac (7314801274500879027001) (5219168095042741775436601) := by simp only [q11EdgeS005G017082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge10 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge9.trans hBridge8
  have hInt11 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (27239715604312082046366552128257662828604170433201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7314801274500879027001 : Int) * (7314801274500879027001 : Int) * (27239715604312082046366552128257662828604170433201 : Int) = (53506317685439684165904470198237468487054001 : Int) * 5219168095042741775436601 * 5219168095042741775436601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F00LogP1 * (q11EdgeS005G017082F00LogY ^ 2)) = N3.frac (53506317685439684165904470198237468487054001) (27239715604312082046366552128257662828604170433201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27239715604312082046366552128257662828604170433201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (27239715604312082046366552128257662828604170433201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53506317685439684165904470198237468487054001 : Int) * 27239715604312082046366552128257662828604170433201 = (53506317685439684165904470198237468487054001 : Int) * 27239715604312082046366552128257662828604170433201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F00LogP1 * (q11EdgeS005G017082F00LogY ^ 2)) = q11EdgeS005G017082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F00LogY ^ 2) 1 q11EdgeS005G017082F00LogP1 q11EdgeS005G017082F00LogP2 q11EdgeS005G017082F00LogP1_exact hBridge19
theorem q11EdgeS005G017082F00LogP3_exact : (q11EdgeS005G017082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082F00LogP3 := by
  have hBridge1 : q11EdgeS005G017082F00LogP3 = N3.frac (391388080799303125327605073358253444335647043822534281585824081001) (142168654600063536846735002656122339846435782901300474787443939087080989801) := by simp only [q11EdgeS005G017082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F00LogP2 = N3.frac (53506317685439684165904470198237468487054001) (27239715604312082046366552128257662828604170433201) := by simp only [q11EdgeS005G017082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge10 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge9.trans hBridge8
  have hInt11 : (27239715604312082046366552128257662828604170433201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (142168654600063536846735002656122339846435782901300474787443939087080989801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53506317685439684165904470198237468487054001 : Int) * (7314801274500879027001 : Int) * (142168654600063536846735002656122339846435782901300474787443939087080989801 : Int) = (391388080799303125327605073358253444335647043822534281585824081001 : Int) * 27239715604312082046366552128257662828604170433201 * 5219168095042741775436601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F00LogP2 * (q11EdgeS005G017082F00LogY ^ 2)) = N3.frac (391388080799303125327605073358253444335647043822534281585824081001) (142168654600063536846735002656122339846435782901300474787443939087080989801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142168654600063536846735002656122339846435782901300474787443939087080989801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (142168654600063536846735002656122339846435782901300474787443939087080989801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (391388080799303125327605073358253444335647043822534281585824081001 : Int) * 142168654600063536846735002656122339846435782901300474787443939087080989801 = (391388080799303125327605073358253444335647043822534281585824081001 : Int) * 142168654600063536846735002656122339846435782901300474787443939087080989801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F00LogP2 * (q11EdgeS005G017082F00LogY ^ 2)) = q11EdgeS005G017082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F00LogY ^ 2) 2 q11EdgeS005G017082F00LogP2 q11EdgeS005G017082F00LogP3 q11EdgeS005G017082F00LogP2_exact hBridge19
theorem q11EdgeS005G017082F00LogP4_exact : (q11EdgeS005G017082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082F00LogP4 := by
  have hBridge1 : q11EdgeS005G017082F00LogP4 = N3.frac (2862926032255195520549090977742764941550552292459003399022253706724668112240535890108001) (742002106203803137192375838227223669762238569901669534502989254835665318912646131417210284003106401) := by simp only [q11EdgeS005G017082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F00LogP3 = N3.frac (391388080799303125327605073358253444335647043822534281585824081001) (142168654600063536846735002656122339846435782901300474787443939087080989801) := by simp only [q11EdgeS005G017082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge10 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge9.trans hBridge8
  have hInt11 : (142168654600063536846735002656122339846435782901300474787443939087080989801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (742002106203803137192375838227223669762238569901669534502989254835665318912646131417210284003106401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (391388080799303125327605073358253444335647043822534281585824081001 : Int) * (7314801274500879027001 : Int) * (742002106203803137192375838227223669762238569901669534502989254835665318912646131417210284003106401 : Int) = (2862926032255195520549090977742764941550552292459003399022253706724668112240535890108001 : Int) * 142168654600063536846735002656122339846435782901300474787443939087080989801 * 5219168095042741775436601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F00LogP3 * (q11EdgeS005G017082F00LogY ^ 2)) = N3.frac (2862926032255195520549090977742764941550552292459003399022253706724668112240535890108001) (742002106203803137192375838227223669762238569901669534502989254835665318912646131417210284003106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (742002106203803137192375838227223669762238569901669534502989254835665318912646131417210284003106401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (742002106203803137192375838227223669762238569901669534502989254835665318912646131417210284003106401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2862926032255195520549090977742764941550552292459003399022253706724668112240535890108001 : Int) * 742002106203803137192375838227223669762238569901669534502989254835665318912646131417210284003106401 = (2862926032255195520549090977742764941550552292459003399022253706724668112240535890108001 : Int) * 742002106203803137192375838227223669762238569901669534502989254835665318912646131417210284003106401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F00LogP3 * (q11EdgeS005G017082F00LogY ^ 2)) = q11EdgeS005G017082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F00LogY ^ 2) 3 q11EdgeS005G017082F00LogP3 q11EdgeS005G017082F00LogP4 q11EdgeS005G017082F00LogP3_exact hBridge19
theorem q11EdgeS005G017082F00LogP5_exact : (q11EdgeS005G017082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082F00LogP5 := by
  have hBridge1 : q11EdgeS005G017082F00LogP5 = N3.frac (20941734989542048892243399737594325028923339295474033924439347380485242866014664298068420787101389001685135001) (3872633719153405388692203771529264450946164656122716907604425254191849224558026061804654927681136855698908395298642032783001) := by simp only [q11EdgeS005G017082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F00LogP4 = N3.frac (2862926032255195520549090977742764941550552292459003399022253706724668112240535890108001) (742002106203803137192375838227223669762238569901669534502989254835665318912646131417210284003106401) := by simp only [q11EdgeS005G017082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge10 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge9.trans hBridge8
  have hInt11 : (742002106203803137192375838227223669762238569901669534502989254835665318912646131417210284003106401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3872633719153405388692203771529264450946164656122716907604425254191849224558026061804654927681136855698908395298642032783001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2862926032255195520549090977742764941550552292459003399022253706724668112240535890108001 : Int) * (7314801274500879027001 : Int) * (3872633719153405388692203771529264450946164656122716907604425254191849224558026061804654927681136855698908395298642032783001 : Int) = (20941734989542048892243399737594325028923339295474033924439347380485242866014664298068420787101389001685135001 : Int) * 742002106203803137192375838227223669762238569901669534502989254835665318912646131417210284003106401 * 5219168095042741775436601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F00LogP4 * (q11EdgeS005G017082F00LogY ^ 2)) = N3.frac (20941734989542048892243399737594325028923339295474033924439347380485242866014664298068420787101389001685135001) (3872633719153405388692203771529264450946164656122716907604425254191849224558026061804654927681136855698908395298642032783001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3872633719153405388692203771529264450946164656122716907604425254191849224558026061804654927681136855698908395298642032783001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3872633719153405388692203771529264450946164656122716907604425254191849224558026061804654927681136855698908395298642032783001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20941734989542048892243399737594325028923339295474033924439347380485242866014664298068420787101389001685135001 : Int) * 3872633719153405388692203771529264450946164656122716907604425254191849224558026061804654927681136855698908395298642032783001 = (20941734989542048892243399737594325028923339295474033924439347380485242866014664298068420787101389001685135001 : Int) * 3872633719153405388692203771529264450946164656122716907604425254191849224558026061804654927681136855698908395298642032783001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F00LogP4 * (q11EdgeS005G017082F00LogY ^ 2)) = q11EdgeS005G017082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F00LogY ^ 2) 4 q11EdgeS005G017082F00LogP4 q11EdgeS005G017082F00LogP5 q11EdgeS005G017082F00LogP4_exact hBridge19
theorem q11EdgeS005G017082F00LogP6_exact : (q11EdgeS005G017082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082F00LogP6 := by
  have hBridge1 : q11EdgeS005G017082F00LogP6 = N3.frac (153184629791761831758826927478369078373369073367814189153344980909635663124900364292161801776871486284263999946476444442666209162001) (20211926350792167056035687497627572045161175221783618384278575140971722939659725594744752308706971202073924192381322737039447597419631062721866019601) := by simp only [q11EdgeS005G017082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F00LogP5 = N3.frac (20941734989542048892243399737594325028923339295474033924439347380485242866014664298068420787101389001685135001) (3872633719153405388692203771529264450946164656122716907604425254191849224558026061804654927681136855698908395298642032783001) := by simp only [q11EdgeS005G017082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge10 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge9.trans hBridge8
  have hInt11 : (3872633719153405388692203771529264450946164656122716907604425254191849224558026061804654927681136855698908395298642032783001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20211926350792167056035687497627572045161175221783618384278575140971722939659725594744752308706971202073924192381322737039447597419631062721866019601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20941734989542048892243399737594325028923339295474033924439347380485242866014664298068420787101389001685135001 : Int) * (7314801274500879027001 : Int) * (20211926350792167056035687497627572045161175221783618384278575140971722939659725594744752308706971202073924192381322737039447597419631062721866019601 : Int) = (153184629791761831758826927478369078373369073367814189153344980909635663124900364292161801776871486284263999946476444442666209162001 : Int) * 3872633719153405388692203771529264450946164656122716907604425254191849224558026061804654927681136855698908395298642032783001 * 5219168095042741775436601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F00LogP5 * (q11EdgeS005G017082F00LogY ^ 2)) = N3.frac (153184629791761831758826927478369078373369073367814189153344980909635663124900364292161801776871486284263999946476444442666209162001) (20211926350792167056035687497627572045161175221783618384278575140971722939659725594744752308706971202073924192381322737039447597419631062721866019601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20211926350792167056035687497627572045161175221783618384278575140971722939659725594744752308706971202073924192381322737039447597419631062721866019601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20211926350792167056035687497627572045161175221783618384278575140971722939659725594744752308706971202073924192381322737039447597419631062721866019601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (153184629791761831758826927478369078373369073367814189153344980909635663124900364292161801776871486284263999946476444442666209162001 : Int) * 20211926350792167056035687497627572045161175221783618384278575140971722939659725594744752308706971202073924192381322737039447597419631062721866019601 = (153184629791761831758826927478369078373369073367814189153344980909635663124900364292161801776871486284263999946476444442666209162001 : Int) * 20211926350792167056035687497627572045161175221783618384278575140971722939659725594744752308706971202073924192381322737039447597419631062721866019601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F00LogP5 * (q11EdgeS005G017082F00LogY ^ 2)) = q11EdgeS005G017082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F00LogY ^ 2) 5 q11EdgeS005G017082F00LogP5 q11EdgeS005G017082F00LogP6 q11EdgeS005G017082F00LogP5_exact hBridge19
def q11EdgeS005G017082F00LogPositive : QI := ⟨((844486632071 : Rat) / 1099511627776), ((844486632073 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G017082F00LogPositive_exact : logPos q11EdgeS005G017082F00LogArgument q11EdgeS005G017082F00LogK = q11EdgeS005G017082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082F00LogArgument q11EdgeS005G017082F00LogK q11EdgeS005G017082F00LogDown q11EdgeS005G017082F00LogUp q11EdgeS005G017082F00LogY q11EdgeS005G017082F00LogH0 q11EdgeS005G017082F00LogP6 q11EdgeS005G017082F00LogPositive
    q11EdgeS005G017082F00LogDown_exact q11EdgeS005G017082F00LogUp_exact q11EdgeS005G017082F00LogY_exact q11EdgeS005G017082F00LogH0_exact q11EdgeS005G017082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F00LogDown = N3.frac (1185038239275) (1099511627776) := by simp only [q11EdgeS005G017082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082F00LogUp = N3.frac (296259559819) (274877906944) := by simp only [q11EdgeS005G017082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082F00LogY = N3.frac (85526611499) (2284549867051) := by simp only [q11EdgeS005G017082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082F00LogH0 = N3.frac (1917849998482966652395052342779694071666470285394898344314353065126635727996142002273780631413644262841166037665261997515693844) (1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495) := by simp only [q11EdgeS005G017082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082F00LogP6 = N3.frac (153184629791761831758826927478369078373369073367814189153344980909635663124900364292161801776871486284263999946476444442666209162001) (20211926350792167056035687497627572045161175221783618384278575140971722939659725594744752308706971202073924192381322737039447597419631062721866019601) := by simp only [q11EdgeS005G017082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1185038239275 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2284549867051 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2284549867051 ≤ (85526611499 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G017082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85526611499 : Int) * (1917849998482966652395052342779694071666470285394898344314353065126635727996142002273780631413644262841166037665261997515693844 : Int) * (4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245 : Int) = (164027211733610428248364219590688672613491667603597124490772010130605619145219074799305610696865668035806649647550063869573450551213912156 : Int) * 2284549867051 * 1916953690980935667402640866906985903218351504780744869264190500824965366156222900593304189202162743570959655672827806227585495 := by decide +kernel
  have hBridge21 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogH0) = N3.frac (164027211733610428248364219590688672613491667603597124490772010130605619145219074799305610696865668035806649647550063869573450551213912156) (4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (164027211733610428248364219590688672613491667603597124490772010130605619145219074799305610696865668035806649647550063869573450551213912156 : Int) * (4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245 : Int) = (328054423467220856496728439181377345226983335207194248981544020261211238290438149598611221393731336071613299295100127739146901102427824312 : Int) * 1 * 4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogH0)) = N3.frac (328054423467220856496728439181377345226983335207194248981544020261211238290438149598611221393731336071613299295100127739146901102427824312) (4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (20211926350792167056035687497627572045161175221783618384278575140971722939659725594744752308706971202073924192381322737039447597419631062721866019601 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (46175153657546848836398511939816452593684887020792680818893338266854663224750033002653265791136436369414869169178603405998993442027499514998708857270099110066651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85526611499 : Int) * (153184629791761831758826927478369078373369073367814189153344980909635663124900364292161801776871486284263999946476444442666209162001 : Int) * (46175153657546848836398511939816452593684887020792680818893338266854663224750033002653265791136436369414869169178603405998993442027499514998708857270099110066651 : Int) = (13101362319818155455573790490422319892173819605670671686537835918579980985718593769899294551418335491084954200574047657802770450733533880449499 : Int) * 2284549867051 * 20211926350792167056035687497627572045161175221783618384278575140971722939659725594744752308706971202073924192381322737039447597419631062721866019601 := by decide +kernel
  have hBridge31 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogP6) = N3.frac (13101362319818155455573790490422319892173819605670671686537835918579980985718593769899294551418335491084954200574047657802770450733533880449499) (46175153657546848836398511939816452593684887020792680818893338266854663224750033002653265791136436369414869169178603405998993442027499514998708857270099110066651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2284549867051 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (85526611499 : Int) * (85526611499 : Int) * (5219168095042741775436601 : Int) = (7314801274500879027001 : Int) * 2284549867051 * 2284549867051 := by decide +kernel
  have hBridge36 : (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) = N3.frac (7314801274500879027001) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G017082F00LogY ^ 2) = (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogY) := pow_two q11EdgeS005G017082F00LogY
  have hBridge38 : (q11EdgeS005G017082F00LogY ^ 2) = N3.frac (7314801274500879027001) (5219168095042741775436601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5219168095042741775436601 - (7314801274500879027001 : Int) * 1) * (5219168095042741775436601 : Int) = (5211853293768240896409600 : Int) * 1 * 5219168095042741775436601 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G017082F00LogY ^ 2)) = N3.frac (5211853293768240896409600) (5219168095042741775436601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (46175153657546848836398511939816452593684887020792680818893338266854663224750033002653265791136436369414869169178603405998993442027499514998708857270099110066651 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5219168095042741775436601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (46110437965951226535971075224023410040122553080897197955069166918130441877646471056110595301287684730484388684002450177206517582591537041313329738655800596889600 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5211853293768240896409600 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (13101362319818155455573790490422319892173819605670671686537835918579980985718593769899294551418335491084954200574047657802770450733533880449499 : Int) * 5219168095042741775436601 * (46110437965951226535971075224023410040122553080897197955069166918130441877646471056110595301287684730484388684002450177206517582591537041313329738655800596889600 : Int) = (13101362319818155455573790490422319892173819605670671686537835918579980985718593769899294551418335491084954200574047657802770450733533880449499 : Int) * 46175153657546848836398511939816452593684887020792680818893338266854663224750033002653265791136436369414869169178603405998993442027499514998708857270099110066651 * (5211853293768240896409600 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogP6) / ((1 : Rat) - (q11EdgeS005G017082F00LogY ^ 2))) = N3.frac (13101362319818155455573790490422319892173819605670671686537835918579980985718593769899294551418335491084954200574047657802770450733533880449499) (46110437965951226535971075224023410040122553080897197955069166918130441877646471056110595301287684730484388684002450177206517582591537041313329738655800596889600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (46110437965951226535971075224023410040122553080897197955069166918130441877646471056110595301287684730484388684002450177206517582591537041313329738655800596889600 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (13101362319818155455573790490422319892173819605670671686537835918579980985718593769899294551418335491084954200574047657802770450733533880449499 : Int) * (23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800 : Int) = (13101362319818155455573790490422319892173819605670671686537835918579980985718593769899294551418335491084954200574047657802770450733533880449499 : Int) * 1 * 46110437965951226535971075224023410040122553080897197955069166918130441877646471056110595301287684730484388684002450177206517582591537041313329738655800596889600 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogP6) / ((1 : Rat) - (q11EdgeS005G017082F00LogY ^ 2)))) = N3.frac (13101362319818155455573790490422319892173819605670671686537835918579980985718593769899294551418335491084954200574047657802770450733533880449499) (23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G017082F00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G017082F00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G017082F00LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G017082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((296259559819 : Int) * 1099511627776 - (1185038239275 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G017082F00LogUp - q11EdgeS005G017082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1185038239275 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1185038239275 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1185038239275 : Int) = (1 : Int) * 1099511627776 * (1185038239275 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G017082F00LogUp - q11EdgeS005G017082F00LogDown) / q11EdgeS005G017082F00LogDown) = N3.frac (1) (1185038239275) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7685072994325204422661845870670568340020425513482866325844861153021740312941078509351765883547947455080731447333741696201086263765256173552221623109300099481600 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((328054423467220856496728439181377345226983335207194248981544020261211238290438149598611221393731336071613299295100127739146901102427824312 : Int) * 23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800 - (13101362319818155455573790490422319892173819605670671686537835918579980985718593769899294551418335491084954200574047657802770450733533880449499 : Int) * 4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245) * (7685072994325204422661845870670568340020425513482866325844861153021740312941078509351765883547947455080731447333741696201086263765256173552221623109300099481600 : Int) = (575680648984133437668686239774863831644862339877984057917392699728411707997281382980698714501766152328818699844921117784109582790719288589591590372436821126327 : Int) * 4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245 * 23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogP6) / ((1 : Rat) - (q11EdgeS005G017082F00LogY ^ 2))))) = N3.frac (575680648984133437668686239774863831644862339877984057917392699728411707997281382980698714501766152328818699844921117784109582790719288589591590372436821126327) (7685072994325204422661845870670568340020425513482866325844861153021740312941078509351765883547947455080731447333741696201086263765256173552221623109300099481600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G017082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7685072994325204422661845870670568340020425513482866325844861153021740312941078509351765883547947455080731447333741696201086263765256173552221623109300099481600 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (146581134687904442265736501134311072159203062314660383717438910541949087389775819956813161536177586652388218828844865726491666102700351210636551344095232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((575680648984133437668686239774863831644862339877984057917392699728411707997281382980698714501766152328818699844921117784109582790719288589591590372436821126327 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7685072994325204422661845870670568340020425513482866325844861153021740312941078509351765883547947455080731447333741696201086263765256173552221623109300099481600) * (146581134687904442265736501134311072159203062314660383717438910541949087389775819956813161536177586652388218828844865726491666102700351210636551344095232000000000000000000000 : Int) = (112582537219963559376906014903907339445882732036145516552751236259274105203111061514932508085477790858551105544892512747693700279236115430459011740105423080738306116152446619 : Int) * 7685072994325204422661845870670568340020425513482866325844861153021740312941078509351765883547947455080731447333741696201086263765256173552221623109300099481600 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogP6) / ((1 : Rat) - (q11EdgeS005G017082F00LogY ^ 2))))) + ((q11EdgeS005G017082F00LogK : Rat) * L2.lo)) = N3.frac (112582537219963559376906014903907339445882732036145516552751236259274105203111061514932508085477790858551105544892512747693700279236115430459011740105423080738306116152446619) (146581134687904442265736501134311072159203062314660383717438910541949087389775819956813161536177586652388218828844865726491666102700351210636551344095232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((328054423467220856496728439181377345226983335207194248981544020261211238290438149598611221393731336071613299295100127739146901102427824312 : Int) * 23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800 + (13101362319818155455573790490422319892173819605670671686537835918579980985718593769899294551418335491084954200574047657802770450733533880449499 : Int) * 4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245) * (23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800 : Int) = (1727041946952400339208783358960902406082168000478591958099817310526578497067515986102058114942485996785045202371434335522237149520253181374315672584378224277979 : Int) * 4379376299873420316740287146978654030780616083270236481982256784854811733073878562446754674462602245586701286351843502670446432450986025245 * 23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogP6) / ((1 : Rat) - (q11EdgeS005G017082F00LogY ^ 2))))) = N3.frac (1727041946952400339208783358960902406082168000478591958099817310526578497067515986102058114942485996785045202371434335522237149520253181374315672584378224277979) (23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1185038239275 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7685072994325204422661845870670568340020425513482866325844861153021740312941078509351765883547947455080731447333741696201086263765256173552221623109300099481600 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1727041946952400339208783358960902406082168000478591958099817310526578497067515986102058114942485996785045202371434335522237149520253181374315672584378224277979 : Int) * 1185038239275 + (1 : Int) * 23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800) * (7685072994325204422661845870670568340020425513482866325844861153021740312941078509351765883547947455080731447333741696201086263765256173552221623109300099481600 : Int) = (575680648990618530799045577936752980644510075383381344683325747651077372224748741862245747181854365389556364121228100855553781883558591717139292442541371970377 : Int) * 23055218982975613267985537612011705020061276540448598977534583459065220938823235528055297650643842365242194342001225088603258791295768520656664869327900298444800 * 1185038239275 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogP6) / ((1 : Rat) - (q11EdgeS005G017082F00LogY ^ 2))))) + ((q11EdgeS005G017082F00LogUp - q11EdgeS005G017082F00LogDown) / q11EdgeS005G017082F00LogDown)) = N3.frac (575680648990618530799045577936752980644510075383381344683325747651077372224748741862245747181854365389556364121228100855553781883558591717139292442541371970377) (7685072994325204422661845870670568340020425513482866325844861153021740312941078509351765883547947455080731447333741696201086263765256173552221623109300099481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G017082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7685072994325204422661845870670568340020425513482866325844861153021740312941078509351765883547947455080731447333741696201086263765256173552221623109300099481600 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (146581134687904442265736501134311072159203062314660383717438910541949087389775819956813161536177586652388218828844865726491666102700351210636551344095232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((575680648990618530799045577936752980644510075383381344683325747651077372224748741862245747181854365389556364121228100855553781883558591717139292442541371970377 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7685072994325204422661845870670568340020425513482866325844861153021740312941078509351765883547947455080731447333741696201086263765256173552221623109300099481600) * (146581134687904442265736501134311072159203062314660383717438910541949087389775819956813161536177586652388218828844865726491666102700351210636551344095232000000000000000000000 : Int) = (112582537220087252712211122233394460139515040640883138911186933308150839565776470985196347292040391787240860606230077798324745249561071271976437054701023342762274271500448101 : Int) * 7685072994325204422661845870670568340020425513482866325844861153021740312941078509351765883547947455080731447333741696201086263765256173552221623109300099481600 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogP6) / ((1 : Rat) - (q11EdgeS005G017082F00LogY ^ 2))))) + ((q11EdgeS005G017082F00LogUp - q11EdgeS005G017082F00LogDown) / q11EdgeS005G017082F00LogDown)) + ((q11EdgeS005G017082F00LogK : Rat) * L2.hi)) = N3.frac (112582537220087252712211122233394460139515040640883138911186933308150839565776470985196347292040391787240860606230077798324745249561071271976437054701023342762274271500448101) (146581134687904442265736501134311072159203062314660383717438910541949087389775819956813161536177586652388218828844865726491666102700351210636551344095232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (146581134687904442265736501134311072159203062314660383717438910541949087389775819956813161536177586652388218828844865726491666102700351210636551344095232000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (844486632071 : Int) * 146581134687904442265736501134311072159203062314660383717438910541949087389775819956813161536177586652388218828844865726491666102700351210636551344095232000000000000000000000 ≤ (112582537219963559376906014903907339445882732036145516552751236259274105203111061514932508085477790858551105544892512747693700279236115430459011740105423080738306116152446619 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (112582537219963559376906014903907339445882732036145516552751236259274105203111061514932508085477790858551105544892512747693700279236115430459011740105423080738306116152446619 : Int) * 1099511627776 < ((844486632071 : Int)+1) * 146581134687904442265736501134311072159203062314660383717438910541949087389775819956813161536177586652388218828844865726491666102700351210636551344095232000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogP6) / ((1 : Rat) - (q11EdgeS005G017082F00LogY ^ 2))))) + ((q11EdgeS005G017082F00LogK : Rat) * L2.lo))) = N3.frac (844486632071) 1099511627776 := root129_rdn_cert (844486632071 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (146581134687904442265736501134311072159203062314660383717438910541949087389775819956813161536177586652388218828844865726491666102700351210636551344095232000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((844486632073 : Int)-1) * 146581134687904442265736501134311072159203062314660383717438910541949087389775819956813161536177586652388218828844865726491666102700351210636551344095232000000000000000000000 < (112582537220087252712211122233394460139515040640883138911186933308150839565776470985196347292040391787240860606230077798324745249561071271976437054701023342762274271500448101 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (112582537220087252712211122233394460139515040640883138911186933308150839565776470985196347292040391787240860606230077798324745249561071271976437054701023342762274271500448101 : Int) * 1099511627776 ≤ (844486632073 : Int) * 146581134687904442265736501134311072159203062314660383717438910541949087389775819956813161536177586652388218828844865726491666102700351210636551344095232000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogP6) / ((1 : Rat) - (q11EdgeS005G017082F00LogY ^ 2))))) + ((q11EdgeS005G017082F00LogUp - q11EdgeS005G017082F00LogDown) / q11EdgeS005G017082F00LogDown)) + ((q11EdgeS005G017082F00LogK : Rat) * L2.hi))) = N3.frac (844486632073) 1099511627776 := root129_rup_cert (844486632073 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G017082F00LogPositive.lo = N3.frac (844486632071) (1099511627776) := by simp only [q11EdgeS005G017082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G017082F00LogPositive.hi = N3.frac (844486632073) (1099511627776) := by simp only [q11EdgeS005G017082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (844486632071 : Int) * 1099511627776 = (844486632071 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogP6) / ((1 : Rat) - (q11EdgeS005G017082F00LogY ^ 2))))) + ((q11EdgeS005G017082F00LogK : Rat) * L2.lo))) = q11EdgeS005G017082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (844486632073 : Int) * 1099511627776 = (844486632073 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F00LogY * q11EdgeS005G017082F00LogP6) / ((1 : Rat) - (q11EdgeS005G017082F00LogY ^ 2))))) + ((q11EdgeS005G017082F00LogUp - q11EdgeS005G017082F00LogDown) / q11EdgeS005G017082F00LogDown)) + ((q11EdgeS005G017082F00LogK : Rat) * L2.hi))) = q11EdgeS005G017082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G017082F00LogValue : QI := ⟨((844486632071 : Rat) / 1099511627776), ((844486632073 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G017082F00LogValue_exact : logI q11EdgeS005G017082F00LogArgument = q11EdgeS005G017082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082F00LogArgument q11EdgeS005G017082F00LogK q11EdgeS005G017082F00LogPositive q11EdgeS005G017082F00LogValue q11EdgeS005G017082F00LogK_exact q11EdgeS005G017082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F00LogArgument = N3.frac (44473732582156990664726271938561253654428761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20631986582389615662979396202888244025000000 < (44473732582156990664726271938561253654428761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082F00LogPositive.lo = N3.frac (844486632071) (1099511627776) := by simp only [q11EdgeS005G017082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082F00LogPositive.hi = N3.frac (844486632073) (1099511627776) := by simp only [q11EdgeS005G017082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082F00LogValue.lo = N3.frac (844486632071) (1099511627776) := by simp only [q11EdgeS005G017082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082F00LogValue.hi = N3.frac (844486632073) (1099511627776) := by simp only [q11EdgeS005G017082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (844486632071 : Int) * 1099511627776 = (844486632071 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082F00LogPositive.lo = q11EdgeS005G017082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (844486632073 : Int) * 1099511627776 = (844486632073 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082F00LogPositive.hi = q11EdgeS005G017082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082F00AtanMagnitude : Rat := ((4784627183265168758181 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082F00AtanReduced : Rat := ((4645543595675000000000 : Rat) / 4784627183265168758181)
def q11EdgeS005G017082F00AtanRatio : Rat := ((4228292832904493725457 : Rat) / 33075139520085675032724)
def q11EdgeS005G017082F00AtanDown : Rat := ((140560469369 : Rat) / 1099511627776)
def q11EdgeS005G017082F00AtanUp : Rat := ((70280234685 : Rat) / 549755813888)
def q11EdgeS005G017082F00AtanIndex : Nat := 3
theorem q11EdgeS005G017082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082F00AtanArgument = q11EdgeS005G017082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082F00AtanArgument = N3.frac (4784627183265168758181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4645543595675000000000 ≤ (4784627183265168758181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G017082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082F00AtanMagnitude = N3.frac (4784627183265168758181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4784627183265168758181 : Int) * 4645543595675000000000 = (4784627183265168758181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082F00AtanArgument = q11EdgeS005G017082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082F00AtanMagnitude = q11EdgeS005G017082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G017082F00AtanMagnitude = N3.frac (4784627183265168758181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4645543595675000000000 < (4784627183265168758181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G017082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4784627183265168758181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4784627183265168758181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4645543595675000000000 * (4784627183265168758181 : Int) = (4645543595675000000000 : Int) * 1 * (4784627183265168758181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G017082F00AtanMagnitude) = N3.frac (4645543595675000000000) (4784627183265168758181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G017082F00AtanReduced = N3.frac (4645543595675000000000) (4784627183265168758181) := by simp only [q11EdgeS005G017082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4784627183265168758181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4784627183265168758181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4645543595675000000000 : Int) * 4784627183265168758181 = (4645543595675000000000 : Int) * 4784627183265168758181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G017082F00AtanMagnitude) = q11EdgeS005G017082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G017082F00AtanIndex_exact : atIdx q11EdgeS005G017082F00AtanReduced = q11EdgeS005G017082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G017082F00AtanReduced = N3.frac (4645543595675000000000) (4784627183265168758181) := by simp only [q11EdgeS005G017082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4784627183265168758181 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4784627183265168758181 ≤ (4645543595675000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4784627183265168758181 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4784627183265168758181 ≤ (4645543595675000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (4784627183265168758181 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 4784627183265168758181 ≤ (4645543595675000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G017082F00AtanIndex]
theorem q11EdgeS005G017082F00AtanRatio_exact : (q11EdgeS005G017082F00AtanReduced - (q11EdgeS005G017082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082F00AtanReduced * ((q11EdgeS005G017082F00AtanIndex : Rat) / 4)) = q11EdgeS005G017082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G017082F00AtanReduced = N3.frac (4645543595675000000000) (4784627183265168758181) := by simp only [q11EdgeS005G017082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G017082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G017082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G017082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4784627183265168758181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19138508733060675032724 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4645543595675000000000 : Int) * 4 - (3 : Int) * 4784627183265168758181) * (19138508733060675032724 : Int) = (4228292832904493725457 : Int) * 4784627183265168758181 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082F00AtanReduced - ((q11EdgeS005G017082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4228292832904493725457) (19138508733060675032724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4784627183265168758181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1594875727755056252727 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4645543595675000000000 : Int) * (3 : Int) * (1594875727755056252727 : Int) = (1161385898918750000000 : Int) * 4784627183265168758181 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082F00AtanReduced * ((q11EdgeS005G017082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1161385898918750000000) (1594875727755056252727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1594875727755056252727 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1594875727755056252727 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1594875727755056252727 + (1161385898918750000000 : Int) * 1) * (1594875727755056252727 : Int) = (2756261626673806252727 : Int) * 1 * 1594875727755056252727 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082F00AtanReduced * ((q11EdgeS005G017082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2756261626673806252727) (1594875727755056252727) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19138508733060675032724 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1594875727755056252727 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33075139520085675032724 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2756261626673806252727 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4228292832904493725457 : Int) * 1594875727755056252727 * (33075139520085675032724 : Int) = (4228292832904493725457 : Int) * 19138508733060675032724 * (2756261626673806252727 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082F00AtanReduced - ((q11EdgeS005G017082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082F00AtanReduced * ((q11EdgeS005G017082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4228292832904493725457) (33075139520085675032724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082F00AtanRatio = N3.frac (4228292832904493725457) (33075139520085675032724) := by simp only [q11EdgeS005G017082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (33075139520085675032724 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (33075139520085675032724 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4228292832904493725457 : Int) * 33075139520085675032724 = (4228292832904493725457 : Int) * 33075139520085675032724 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082F00AtanReduced - ((q11EdgeS005G017082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082F00AtanReduced * ((q11EdgeS005G017082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082F00AtanDown_exact : rdn q11EdgeS005G017082F00AtanRatio = q11EdgeS005G017082F00AtanDown := by
  have hBridge1 : q11EdgeS005G017082F00AtanRatio = N3.frac (4228292832904493725457) (33075139520085675032724) := by simp only [q11EdgeS005G017082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (33075139520085675032724 : Nat) := by decide +kernel
  have hInt3 : (140560469369 : Int) * 33075139520085675032724 ≤ (4228292832904493725457 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4228292832904493725457 : Int) * 1099511627776 < ((140560469369 : Int)+1) * 33075139520085675032724 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082F00AtanRatio) = N3.frac (140560469369) 1099511627776 := root129_rdn_cert (140560469369 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (140560469369 : Int) * 1099511627776 = (140560469369 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082F00AtanRatio) = q11EdgeS005G017082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082F00AtanUp_exact : rup q11EdgeS005G017082F00AtanRatio = q11EdgeS005G017082F00AtanUp := by
  have hBridge1 : q11EdgeS005G017082F00AtanRatio = N3.frac (4228292832904493725457) (33075139520085675032724) := by simp only [q11EdgeS005G017082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (33075139520085675032724 : Nat) := by decide +kernel
  have hInt3 : ((140560469370 : Int)-1) * 33075139520085675032724 < (4228292832904493725457 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4228292832904493725457 : Int) * 1099511627776 ≤ (140560469370 : Int) * 33075139520085675032724 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082F00AtanRatio) = N3.frac (140560469370) 1099511627776 := root129_rup_cert (140560469370 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082F00AtanUp = N3.frac (70280234685) (549755813888) := by simp only [q11EdgeS005G017082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (140560469370 : Int) * 549755813888 = (70280234685 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082F00AtanRatio) = q11EdgeS005G017082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082F00AtanH0 : Rat := ((8899225861453453948983956745972035069351610172710843207735425180435500701225111317686375945383821547577542587483991955588213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G017082F00AtanH1 : Rat := ((2443152614437024976275854735523433171881906688785004288600156553009826245652968856591706385312752507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G017082F00AtanH2 : Rat := ((1210311021950818780971552192857923122821387838188116141281316766675662655893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G017082F00AtanH3 : Rat := ((142874105658408057847418439122583695157221222295775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G017082F00AtanH4 : Rat := ((13120368805817818636444487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G017082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082F00AtanP1 : Rat := ((19757245549233587258161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G017082F00AtanP2 : Rat := ((390348751692710393034263625357953173661101921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G017082F00AtanP3 : Rat := ((7712216137029689123156714844915526185641249957123124708944360027281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G017082F00AtanP4 : Rat := ((152372147948057274931135501344101886285993477519529834765828127149902240033746415949890241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G017082F00AtanP5 : Rat := ((3010453941873916270589535106544393812075785664572335812411579787864199255409385334009346484450282808764081506801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G017082F00AtanP6 : Rat := ((59478277744261140638406074657763761483134816730038386183629344876910884311279876889464895222061716165695553523937506179022171064252961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G017082F00AtanH6_exact : hsum (-q11EdgeS005G017082F00AtanDown ^ 2) 6 0 = q11EdgeS005G017082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge8 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (-19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082F00AtanH5_exact : hsum (-q11EdgeS005G017082F00AtanDown ^ 2) 5 1 = q11EdgeS005G017082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge8 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (-19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-19757245549233587258161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH6)) = q11EdgeS005G017082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F00AtanDown ^ 2) 5 0 q11EdgeS005G017082F00AtanH6 q11EdgeS005G017082F00AtanH5 q11EdgeS005G017082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b8003d7aab6280a8 : q11EdgeS005G017082F00AtanH4 = N3.frac (13120368805817818636444487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanH4_exact : hsum (-q11EdgeS005G017082F00AtanDown ^ 2) 4 2 = q11EdgeS005G017082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge8 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (-19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F00AtanH4 = N3.frac (13120368805817818636444487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8003d7aab6280a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19757245549233587258161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-19757245549233587258161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH5) = N3.frac (-19757245549233587258161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-19757245549233587258161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13120368805817818636444487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH5)) = N3.frac (13120368805817818636444487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13120368805817818636444487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13120368805817818636444487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH5)) = q11EdgeS005G017082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F00AtanDown ^ 2) 4 1 q11EdgeS005G017082F00AtanH5 q11EdgeS005G017082F00AtanH4 q11EdgeS005G017082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b2b5d45d7f5bb47 : q11EdgeS005G017082F00AtanH3 = N3.frac (142874105658408057847418439122583695157221222295775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanH3_exact : hsum (-q11EdgeS005G017082F00AtanDown ^ 2) 3 3 = q11EdgeS005G017082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge8 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (-19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F00AtanH3 = N3.frac (142874105658408057847418439122583695157221222295775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b2b5d45d7f5bb47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F00AtanH4 = N3.frac (13120368805817818636444487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8003d7aab6280a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-19757245549233587258161 : Int) * (13120368805817818636444487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-259222348193047293535194188046903398388014208407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH4) = N3.frac (-259222348193047293535194188046903398388014208407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-259222348193047293535194188046903398388014208407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142874105658408057847418439122583695157221222295775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH4)) = N3.frac (142874105658408057847418439122583695157221222295775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142874105658408057847418439122583695157221222295775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142874105658408057847418439122583695157221222295775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH4)) = q11EdgeS005G017082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F00AtanDown ^ 2) 3 2 q11EdgeS005G017082F00AtanH4 q11EdgeS005G017082F00AtanH3 q11EdgeS005G017082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aa5738685226e3ee : q11EdgeS005G017082F00AtanH2 = N3.frac (1210311021950818780971552192857923122821387838188116141281316766675662655893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanH2_exact : hsum (-q11EdgeS005G017082F00AtanDown ^ 2) 2 4 = q11EdgeS005G017082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge8 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (-19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F00AtanH2 = N3.frac (1210311021950818780971552192857923122821387838188116141281316766675662655893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aa5738685226e3ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F00AtanH3 = N3.frac (142874105658408057847418439122583695157221222295775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b2b5d45d7f5bb47
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19757245549233587258161 : Int) * (142874105658408057847418439122583695157221222295775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2822798788120311885934595031383881729411700469337559339391266164024569775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH3) = N3.frac (-2822798788120311885934595031383881729411700469337559339391266164024569775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2822798788120311885934595031383881729411700469337559339391266164024569775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1210311021950818780971552192857923122821387838188116141281316766675662655893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH3)) = N3.frac (1210311021950818780971552192857923122821387838188116141281316766675662655893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1210311021950818780971552192857923122821387838188116141281316766675662655893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1210311021950818780971552192857923122821387838188116141281316766675662655893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH3)) = q11EdgeS005G017082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F00AtanDown ^ 2) 2 3 q11EdgeS005G017082F00AtanH3 q11EdgeS005G017082F00AtanH2 q11EdgeS005G017082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ef8df8c1252050a2 : q11EdgeS005G017082F00AtanH1 = N3.frac (2443152614437024976275854735523433171881906688785004288600156553009826245652968856591706385312752507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanH1_exact : hsum (-q11EdgeS005G017082F00AtanDown ^ 2) 1 5 = q11EdgeS005G017082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge8 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (-19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F00AtanH1 = N3.frac (2443152614437024976275854735523433171881906688785004288600156553009826245652968856591706385312752507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef8df8c1252050a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F00AtanH2 = N3.frac (1210311021950818780971552192857923122821387838188116141281316766675662655893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aa5738685226e3ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19757245549233587258161 : Int) * (1210311021950818780971552192857923122821387838188116141281316766675662655893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-23912412051626168890395335102399520484217034536929660688676504024837537623670978684814825098992773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH2) = N3.frac (-23912412051626168890395335102399520484217034536929660688676504024837537623670978684814825098992773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-23912412051626168890395335102399520484217034536929660688676504024837537623670978684814825098992773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2443152614437024976275854735523433171881906688785004288600156553009826245652968856591706385312752507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH2)) = N3.frac (2443152614437024976275854735523433171881906688785004288600156553009826245652968856591706385312752507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2443152614437024976275854735523433171881906688785004288600156553009826245652968856591706385312752507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2443152614437024976275854735523433171881906688785004288600156553009826245652968856591706385312752507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH2)) = q11EdgeS005G017082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F00AtanDown ^ 2) 1 4 q11EdgeS005G017082F00AtanH2 q11EdgeS005G017082F00AtanH1 q11EdgeS005G017082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2aabcc4e4e7140fc : q11EdgeS005G017082F00AtanH0 = N3.frac (8899225861453453948983956745972035069351610172710843207735425180435500701225111317686375945383821547577542587483991955588213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanH0_exact : hsum (-q11EdgeS005G017082F00AtanDown ^ 2) 0 6 = q11EdgeS005G017082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge8 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (-19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F00AtanH0 = N3.frac (8899225861453453948983956745972035069351610172710843207735425180435500701225111317686375945383821547577542587483991955588213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2aabcc4e4e7140fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F00AtanH1 = N3.frac (2443152614437024976275854735523433171881906688785004288600156553009826245652968856591706385312752507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef8df8c1252050a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19757245549233587258161 : Int) * (2443152614437024976275854735523433171881906688785004288600156553009826245652968856591706385312752507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-48269966117684314173803185018401075200820399442416264222809489977843309063243421705345203731856038347861903401578108959627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH1) = N3.frac (-48269966117684314173803185018401075200820399442416264222809489977843309063243421705345203731856038347861903401578108959627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-48269966117684314173803185018401075200820399442416264222809489977843309063243421705345203731856038347861903401578108959627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8899225861453453948983956745972035069351610172710843207735425180435500701225111317686375945383821547577542587483991955588213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH1)) = N3.frac (8899225861453453948983956745972035069351610172710843207735425180435500701225111317686375945383821547577542587483991955588213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8899225861453453948983956745972035069351610172710843207735425180435500701225111317686375945383821547577542587483991955588213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8899225861453453948983956745972035069351610172710843207735425180435500701225111317686375945383821547577542587483991955588213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082F00AtanDown ^ 2)) * q11EdgeS005G017082F00AtanH1)) = q11EdgeS005G017082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F00AtanDown ^ 2) 0 5 q11EdgeS005G017082F00AtanH1 q11EdgeS005G017082F00AtanH0 q11EdgeS005G017082F00AtanH1_exact hBridge33
theorem q11EdgeS005G017082F00AtanP0_exact : (q11EdgeS005G017082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G017082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b8fc8fa6085cdffa : q11EdgeS005G017082F00AtanP1 = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanP1_exact : (q11EdgeS005G017082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G017082F00AtanP1 = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8fc8fa6085cdffa
  have hBridge2 : q11EdgeS005G017082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge10 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19757245549233587258161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F00AtanP0 * (q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19757245549233587258161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (19757245549233587258161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F00AtanP0 * (q11EdgeS005G017082F00AtanDown ^ 2)) = q11EdgeS005G017082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F00AtanDown ^ 2) 0 q11EdgeS005G017082F00AtanP0 q11EdgeS005G017082F00AtanP1 q11EdgeS005G017082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1546aa938d2c6e02 : q11EdgeS005G017082F00AtanP2 = N3.frac (390348751692710393034263625357953173661101921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanP2_exact : (q11EdgeS005G017082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G017082F00AtanP2 = N3.frac (390348751692710393034263625357953173661101921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1546aa938d2c6e02
  have hBridge2 : q11EdgeS005G017082F00AtanP1 = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8fc8fa6085cdffa
  have hBridge3 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge10 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19757245549233587258161 : Int) * (19757245549233587258161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (390348751692710393034263625357953173661101921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F00AtanP1 * (q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (390348751692710393034263625357953173661101921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (390348751692710393034263625357953173661101921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (390348751692710393034263625357953173661101921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F00AtanP1 * (q11EdgeS005G017082F00AtanDown ^ 2)) = q11EdgeS005G017082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F00AtanDown ^ 2) 1 q11EdgeS005G017082F00AtanP1 q11EdgeS005G017082F00AtanP2 q11EdgeS005G017082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b180a3b703f8a218 : q11EdgeS005G017082F00AtanP3 = N3.frac (7712216137029689123156714844915526185641249957123124708944360027281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanP3_exact : (q11EdgeS005G017082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G017082F00AtanP3 = N3.frac (7712216137029689123156714844915526185641249957123124708944360027281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b180a3b703f8a218
  have hBridge2 : q11EdgeS005G017082F00AtanP2 = N3.frac (390348751692710393034263625357953173661101921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1546aa938d2c6e02
  have hBridge3 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge10 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (390348751692710393034263625357953173661101921 : Int) * (19757245549233587258161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7712216137029689123156714844915526185641249957123124708944360027281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F00AtanP2 * (q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (7712216137029689123156714844915526185641249957123124708944360027281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7712216137029689123156714844915526185641249957123124708944360027281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7712216137029689123156714844915526185641249957123124708944360027281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F00AtanP2 * (q11EdgeS005G017082F00AtanDown ^ 2)) = q11EdgeS005G017082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F00AtanDown ^ 2) 2 q11EdgeS005G017082F00AtanP2 q11EdgeS005G017082F00AtanP3 q11EdgeS005G017082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_29ac0015eef6bdc9 : q11EdgeS005G017082F00AtanP4 = N3.frac (152372147948057274931135501344101886285993477519529834765828127149902240033746415949890241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanP4_exact : (q11EdgeS005G017082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G017082F00AtanP4 = N3.frac (152372147948057274931135501344101886285993477519529834765828127149902240033746415949890241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_29ac0015eef6bdc9
  have hBridge2 : q11EdgeS005G017082F00AtanP3 = N3.frac (7712216137029689123156714844915526185641249957123124708944360027281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b180a3b703f8a218
  have hBridge3 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge10 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7712216137029689123156714844915526185641249957123124708944360027281 : Int) * (19757245549233587258161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (152372147948057274931135501344101886285993477519529834765828127149902240033746415949890241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F00AtanP3 * (q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (152372147948057274931135501344101886285993477519529834765828127149902240033746415949890241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152372147948057274931135501344101886285993477519529834765828127149902240033746415949890241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (152372147948057274931135501344101886285993477519529834765828127149902240033746415949890241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F00AtanP3 * (q11EdgeS005G017082F00AtanDown ^ 2)) = q11EdgeS005G017082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F00AtanDown ^ 2) 3 q11EdgeS005G017082F00AtanP3 q11EdgeS005G017082F00AtanP4 q11EdgeS005G017082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_51f2455ed66a3e11 : q11EdgeS005G017082F00AtanP5 = N3.frac (3010453941873916270589535106544393812075785664572335812411579787864199255409385334009346484450282808764081506801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanP5_exact : (q11EdgeS005G017082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G017082F00AtanP5 = N3.frac (3010453941873916270589535106544393812075785664572335812411579787864199255409385334009346484450282808764081506801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_51f2455ed66a3e11
  have hBridge2 : q11EdgeS005G017082F00AtanP4 = N3.frac (152372147948057274931135501344101886285993477519529834765828127149902240033746415949890241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_29ac0015eef6bdc9
  have hBridge3 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge10 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152372147948057274931135501344101886285993477519529834765828127149902240033746415949890241 : Int) * (19757245549233587258161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3010453941873916270589535106544393812075785664572335812411579787864199255409385334009346484450282808764081506801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F00AtanP4 * (q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (3010453941873916270589535106544393812075785664572335812411579787864199255409385334009346484450282808764081506801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3010453941873916270589535106544393812075785664572335812411579787864199255409385334009346484450282808764081506801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3010453941873916270589535106544393812075785664572335812411579787864199255409385334009346484450282808764081506801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F00AtanP4 * (q11EdgeS005G017082F00AtanDown ^ 2)) = q11EdgeS005G017082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F00AtanDown ^ 2) 4 q11EdgeS005G017082F00AtanP4 q11EdgeS005G017082F00AtanP5 q11EdgeS005G017082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a2c61ea1f3ae9c6a : q11EdgeS005G017082F00AtanP6 = N3.frac (59478277744261140638406074657763761483134816730038386183629344876910884311279876889464895222061716165695553523937506179022171064252961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanP6_exact : (q11EdgeS005G017082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G017082F00AtanP6 = N3.frac (59478277744261140638406074657763761483134816730038386183629344876910884311279876889464895222061716165695553523937506179022171064252961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a2c61ea1f3ae9c6a
  have hBridge2 : q11EdgeS005G017082F00AtanP5 = N3.frac (3010453941873916270589535106544393812075785664572335812411579787864199255409385334009346484450282808764081506801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_51f2455ed66a3e11
  have hBridge3 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (140560469369 : Int) * (140560469369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19757245549233587258161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F00AtanDown ^ 2) = (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanDown) := pow_two q11EdgeS005G017082F00AtanDown
  have hBridge10 : (q11EdgeS005G017082F00AtanDown ^ 2) = N3.frac (19757245549233587258161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3010453941873916270589535106544393812075785664572335812411579787864199255409385334009346484450282808764081506801 : Int) * (19757245549233587258161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (59478277744261140638406074657763761483134816730038386183629344876910884311279876889464895222061716165695553523937506179022171064252961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F00AtanP5 * (q11EdgeS005G017082F00AtanDown ^ 2)) = N3.frac (59478277744261140638406074657763761483134816730038386183629344876910884311279876889464895222061716165695553523937506179022171064252961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59478277744261140638406074657763761483134816730038386183629344876910884311279876889464895222061716165695553523937506179022171064252961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (59478277744261140638406074657763761483134816730038386183629344876910884311279876889464895222061716165695553523937506179022171064252961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F00AtanP5 * (q11EdgeS005G017082F00AtanDown ^ 2)) = q11EdgeS005G017082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F00AtanDown ^ 2) 5 q11EdgeS005G017082F00AtanP5 q11EdgeS005G017082F00AtanP6 q11EdgeS005G017082F00AtanP5_exact hBridge19
def q11EdgeS005G017082F00AtanSeries : QI := ⟨((19658864686362441878329125950195673427679225814167934307760479572864671154839641502146229290842858492315407946657936331588084187984814023892019159462304972542751 : Rat) / (45045 * 2 ^ 520)), ((19658864686560997883612471951104752304557337773763519477477187524365994381690922918268343652732362190055276446634211982019636709982778068112796929010597611171041 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G017082F00AtanShifted : QI := ⟨((11363231556920700379210908229052388669886278408780481119258473314203224230286423973963525575847906802784005874011675691086927320429142515002008429293034502185616179479395013359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11363231556939636155486348293121122889836362314986888270333136362761345036306623579846324796718647445920392635627721953889626283420025261874521136957811900937691250676159638801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G017082F00AtanPositive : QI := ⟨((11798141421520860774486620334744275567093070498945038287554645963911272117878078072762281150981239905566284190370131140520602932039706833532582635020803043205793669055986373359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11798141421539796550835785338779350642310526470098245040535108332951397850619415108483025545281504831365029402640587579702732740373852552104400438346135145722912332015382719761 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G017082F00AtanValue : QI := ⟨((879769701069 : Rat) / 1099511627776), ((879769701071 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e966384539c33925 : q11EdgeS005G017082F00AtanSeries.lo = N3.frac (19658864686362441878329125950195673427679225814167934307760479572864671154839641502146229290842858492315407946657936331588084187984814023892019159462304972542751) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_995b5ee9e09ab9f8 : q11EdgeS005G017082F00AtanSeries.hi = N3.frac (19658864686560997883612471951104752304557337773763519477477187524365994381690922918268343652732362190055276446634211982019636709982778068112796929010597611171041) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanSeries_exact : atser q11EdgeS005G017082F00AtanRatio = q11EdgeS005G017082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082F00AtanRatio q11EdgeS005G017082F00AtanDown q11EdgeS005G017082F00AtanUp q11EdgeS005G017082F00AtanH0 q11EdgeS005G017082F00AtanP6 q11EdgeS005G017082F00AtanSeries
    q11EdgeS005G017082F00AtanDown_exact q11EdgeS005G017082F00AtanUp_exact q11EdgeS005G017082F00AtanH0_exact q11EdgeS005G017082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F00AtanDown = N3.frac (140560469369) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082F00AtanUp = N3.frac (70280234685) (549755813888) := by simp only [q11EdgeS005G017082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082F00AtanH0 = N3.frac (8899225861453453948983956745972035069351610172710843207735425180435500701225111317686375945383821547577542587483991955588213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2aabcc4e4e7140fc
  have hBridge7 : q11EdgeS005G017082F00AtanP6 = N3.frac (59478277744261140638406074657763761483134816730038386183629344876910884311279876889464895222061716165695553523937506179022171064252961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a2c61ea1f3ae9c6a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (140560469369 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G017082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (140560469369 : Int) * (8899225861453453948983956745972035069351610172710843207735425180435500701225111317686375945383821547577542587483991955588213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1250879364106640851615411540864623149496190792372151276395056934930795494394730280143271074019741065586435351020336654051299421763947597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanH0) = N3.frac (1250879364106640851615411540864623149496190792372151276395056934930795494394730280143271074019741065586435351020336654051299421763947597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (140560469369 : Int) * (59478277744261140638406074657763761483134816730038386183629344876910884311279876889464895222061716165695553523937506179022171064252961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8360294636993092474241678161916130353988393417079989323358225339820569429578357796707721403661400308135821979680917845546694106248806455508051609 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanP6) = N3.frac (8360294636993092474241678161916130353988393417079989323358225339820569429578357796707721403661400308135821979680917845546694106248806455508051609) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (8360294636993092474241678161916130353988393417079989323358225339820569429578357796707721403661400308135821979680917845546694106248806455508051609 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8360294636993092474241678161916130353988393417079989323358225339820569429578357796707721403661400308135821979680917845546694106248806455508051609 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanP6) / (13 : Rat)) = N3.frac (8360294636993092474241678161916130353988393417079989323358225339820569429578357796707721403661400308135821979680917845546694106248806455508051609) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1250879364106640851615411540864623149496190792372151276395056934930795494394730280143271074019741065586435351020336654051299421763947597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8360294636993092474241678161916130353988393417079989323358225339820569429578357796707721403661400308135821979680917845546694106248806455508051609 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19658864686362441878329125950195673427679225814167934307760479572864671154839641502146229290842858492315407946657936331588084187984814023892019159462304972542751 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanH0) - ((q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanP6) / (13 : Rat))) = N3.frac (19658864686362441878329125950195673427679225814167934307760479572864671154839641502146229290842858492315407946657936331588084187984814023892019159462304972542751) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1250879364106640851615411540864623149496190792372151276395056934930795494394730280143271074019741065586435351020336654051299421763947597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8360294636993092474241678161916130353988393417079989323358225339820569429578357796707721403661400308135821979680917845546694106248806455508051609 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19658864686420378720163488081042168257341304597521073874140843898875543656444598048293207310374043001642781450793317577907272948654452614048323388198975770193121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanH0) + ((q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanP6) / (13 : Rat))) = N3.frac (19658864686420378720163488081042168257341304597521073874140843898875543656444598048293207310374043001642781450793317577907272948654452614048323388198975770193121) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((70280234685 : Int) * 1099511627776 - (140560469369 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G017082F00AtanUp - q11EdgeS005G017082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((19658864686420378720163488081042168257341304597521073874140843898875543656444598048293207310374043001642781450793317577907272948654452614048323388198975770193121 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19658864686560997883612471951104752304557337773763519477477187524365994381690922918268343652732362190055276446634211982019636709982778068112796929010597611171041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanH0) + ((q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G017082F00AtanUp - q11EdgeS005G017082F00AtanDown)) = N3.frac (19658864686560997883612471951104752304557337773763519477477187524365994381690922918268343652732362190055276446634211982019636709982778068112796929010597611171041) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G017082F00AtanSeries.lo = N3.frac (19658864686362441878329125950195673427679225814167934307760479572864671154839641502146229290842858492315407946657936331588084187984814023892019159462304972542751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e966384539c33925
  have hBridge52 : q11EdgeS005G017082F00AtanSeries.hi = N3.frac (19658864686560997883612471951104752304557337773763519477477187524365994381690922918268343652732362190055276446634211982019636709982778068112796929010597611171041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_995b5ee9e09ab9f8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (19658864686362441878329125950195673427679225814167934307760479572864671154839641502146229290842858492315407946657936331588084187984814023892019159462304972542751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19658864686362441878329125950195673427679225814167934307760479572864671154839641502146229290842858492315407946657936331588084187984814023892019159462304972542751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanH0) - ((q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanP6) / (13 : Rat))) = q11EdgeS005G017082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (19658864686560997883612471951104752304557337773763519477477187524365994381690922918268343652732362190055276446634211982019636709982778068112796929010597611171041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19658864686560997883612471951104752304557337773763519477477187524365994381690922918268343652732362190055276446634211982019636709982778068112796929010597611171041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanH0) + ((q11EdgeS005G017082F00AtanDown * q11EdgeS005G017082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G017082F00AtanUp - q11EdgeS005G017082F00AtanDown)) = q11EdgeS005G017082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_faf19a1f798a4dc7 : q11EdgeS005G017082F00AtanShifted.lo = N3.frac (11363231556920700379210908229052388669886278408780481119258473314203224230286423973963525575847906802784005874011675691086927320429142515002008429293034502185616179479395013359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b8c8d8abba3d965 : q11EdgeS005G017082F00AtanShifted.hi = N3.frac (11363231556939636155486348293121122889836362314986888270333136362761345036306623579846324796718647445920392635627721953889626283420025261874521136957811900937691250676159638801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanShifted_exact : atanS q11EdgeS005G017082F00AtanReduced = q11EdgeS005G017082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082F00AtanReduced q11EdgeS005G017082F00AtanRatio q11EdgeS005G017082F00AtanIndex q11EdgeS005G017082F00AtanSeries q11EdgeS005G017082F00AtanShifted
    q11EdgeS005G017082F00AtanIndex_exact q11EdgeS005G017082F00AtanRatio_exact q11EdgeS005G017082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082F00AtanSeries.lo = N3.frac (19658864686362441878329125950195673427679225814167934307760479572864671154839641502146229290842858492315407946657936331588084187984814023892019159462304972542751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e966384539c33925
  have hBridge9 : q11EdgeS005G017082F00AtanSeries.hi = N3.frac (19658864686560997883612471951104752304557337773763519477477187524365994381690922918268343652732362190055276446634211982019636709982778068112796929010597611171041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_995b5ee9e09ab9f8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19658864686362441878329125950195673427679225814167934307760479572864671154839641502146229290842858492315407946657936331588084187984814023892019159462304972542751 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11363231556920700379210908229052388669886278408780481119258473314203224230286423973963525575847906802784005874011675691086927320429142515002008429293034502185616179479395013359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G017082F00AtanSeries.lo) = N3.frac (11363231556920700379210908229052388669886278408780481119258473314203224230286423973963525575847906802784005874011675691086927320429142515002008429293034502185616179479395013359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19658864686560997883612471951104752304557337773763519477477187524365994381690922918268343652732362190055276446634211982019636709982778068112796929010597611171041 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11363231556939636155486348293121122889836362314986888270333136362761345036306623579846324796718647445920392635627721953889626283420025261874521136957811900937691250676159638801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G017082F00AtanSeries.hi) = N3.frac (11363231556939636155486348293121122889836362314986888270333136362761345036306623579846324796718647445920392635627721953889626283420025261874521136957811900937691250676159638801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082F00AtanShifted.lo = N3.frac (11363231556920700379210908229052388669886278408780481119258473314203224230286423973963525575847906802784005874011675691086927320429142515002008429293034502185616179479395013359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_faf19a1f798a4dc7
  have hBridge21 : q11EdgeS005G017082F00AtanShifted.hi = N3.frac (11363231556939636155486348293121122889836362314986888270333136362761345036306623579846324796718647445920392635627721953889626283420025261874521136957811900937691250676159638801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b8c8d8abba3d965
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11363231556920700379210908229052388669886278408780481119258473314203224230286423973963525575847906802784005874011675691086927320429142515002008429293034502185616179479395013359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11363231556920700379210908229052388669886278408780481119258473314203224230286423973963525575847906802784005874011675691086927320429142515002008429293034502185616179479395013359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G017082F00AtanSeries.lo) = q11EdgeS005G017082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11363231556939636155486348293121122889836362314986888270333136362761345036306623579846324796718647445920392635627721953889626283420025261874521136957811900937691250676159638801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11363231556939636155486348293121122889836362314986888270333136362761345036306623579846324796718647445920392635627721953889626283420025261874521136957811900937691250676159638801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G017082F00AtanSeries.hi) = q11EdgeS005G017082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_693c4863b6a0d9d3 : q11EdgeS005G017082F00AtanPositive.lo = N3.frac (11798141421520860774486620334744275567093070498945038287554645963911272117878078072762281150981239905566284190370131140520602932039706833532582635020803043205793669055986373359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97350336bd4fc957 : q11EdgeS005G017082F00AtanPositive.hi = N3.frac (11798141421539796550835785338779350642310526470098245040535108332951397850619415108483025545281504831365029402640587579702732740373852552104400438346135145722912332015382719761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F00AtanPositive_exact : atanP q11EdgeS005G017082F00AtanMagnitude = q11EdgeS005G017082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082F00AtanMagnitude q11EdgeS005G017082F00AtanReduced q11EdgeS005G017082F00AtanShifted q11EdgeS005G017082F00AtanPositive
    q11EdgeS005G017082F00AtanReduced_exact q11EdgeS005G017082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F00AtanMagnitude = N3.frac (4784627183265168758181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4645543595675000000000 < (4784627183265168758181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G017082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G017082F00AtanShifted.lo = N3.frac (11363231556920700379210908229052388669886278408780481119258473314203224230286423973963525575847906802784005874011675691086927320429142515002008429293034502185616179479395013359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_faf19a1f798a4dc7
  have hBridge24 : q11EdgeS005G017082F00AtanShifted.hi = N3.frac (11363231556939636155486348293121122889836362314986888270333136362761345036306623579846324796718647445920392635627721953889626283420025261874521136957811900937691250676159638801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b8c8d8abba3d965
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11363231556939636155486348293121122889836362314986888270333136362761345036306623579846324796718647445920392635627721953889626283420025261874521136957811900937691250676159638801 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11798141421520860774486620334744275567093070498945038287554645963911272117878078072762281150981239905566284190370131140520602932039706833532582635020803043205793669055986373359 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082F00AtanShifted.hi) = N3.frac (11798141421520860774486620334744275567093070498945038287554645963911272117878078072762281150981239905566284190370131140520602932039706833532582635020803043205793669055986373359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11363231556920700379210908229052388669886278408780481119258473314203224230286423973963525575847906802784005874011675691086927320429142515002008429293034502185616179479395013359 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11798141421539796550835785338779350642310526470098245040535108332951397850619415108483025545281504831365029402640587579702732740373852552104400438346135145722912332015382719761 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082F00AtanShifted.lo) = N3.frac (11798141421539796550835785338779350642310526470098245040535108332951397850619415108483025545281504831365029402640587579702732740373852552104400438346135145722912332015382719761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G017082F00AtanPositive.lo = N3.frac (11798141421520860774486620334744275567093070498945038287554645963911272117878078072762281150981239905566284190370131140520602932039706833532582635020803043205793669055986373359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_693c4863b6a0d9d3
  have hBridge46 : q11EdgeS005G017082F00AtanPositive.hi = N3.frac (11798141421539796550835785338779350642310526470098245040535108332951397850619415108483025545281504831365029402640587579702732740373852552104400438346135145722912332015382719761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97350336bd4fc957
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (11798141421520860774486620334744275567093070498945038287554645963911272117878078072762281150981239905566284190370131140520602932039706833532582635020803043205793669055986373359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11798141421520860774486620334744275567093070498945038287554645963911272117878078072762281150981239905566284190370131140520602932039706833532582635020803043205793669055986373359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082F00AtanShifted.hi) = q11EdgeS005G017082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (11798141421539796550835785338779350642310526470098245040535108332951397850619415108483025545281504831365029402640587579702732740373852552104400438346135145722912332015382719761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11798141421539796550835785338779350642310526470098245040535108332951397850619415108483025545281504831365029402640587579702732740373852552104400438346135145722912332015382719761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082F00AtanShifted.lo) = q11EdgeS005G017082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G017082F00AtanValue_exact : atanI q11EdgeS005G017082F00AtanArgument = q11EdgeS005G017082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082F00AtanArgument q11EdgeS005G017082F00AtanMagnitude q11EdgeS005G017082F00AtanPositive q11EdgeS005G017082F00AtanValue
    q11EdgeS005G017082F00AtanMagnitude_exact q11EdgeS005G017082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F00AtanArgument = N3.frac (4784627183265168758181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4645543595675000000000 ≤ (4784627183265168758181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G017082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082F00AtanPositive.lo = N3.frac (11798141421520860774486620334744275567093070498945038287554645963911272117878078072762281150981239905566284190370131140520602932039706833532582635020803043205793669055986373359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_693c4863b6a0d9d3
  have hBridge10 : q11EdgeS005G017082F00AtanPositive.hi = N3.frac (11798141421539796550835785338779350642310526470098245040535108332951397850619415108483025545281504831365029402640587579702732740373852552104400438346135145722912332015382719761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97350336bd4fc957
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (879769701069 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (11798141421520860774486620334744275567093070498945038287554645963911272117878078072762281150981239905566284190370131140520602932039706833532582635020803043205793669055986373359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4319155628908845498152606089753269193622863259786951892274089702220633541317998859060248239265747617590093253545329009004199184390686012038466914652313169743018649228970819584 rfl
  have hInt13 : (11798141421520860774486620334744275567093070498945038287554645963911272117878078072762281150981239905566284190370131140520602932039706833532582635020803043205793669055986373359 : Int) * 1099511627776 < ((879769701069 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10425832364359325555321806899606651187537000836614033451953396265368401144586857673411441891616287658296075815107265330856819947720254740970251437874031022256981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS005G017082F00AtanPositive.lo) = N3.frac (879769701069) 1099511627776 := root129_rdn_cert (879769701069 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((879769701071 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (11798141421539796550835785338779350642310526470098245040535108332951397850619415108483025545281504831365029402640587579702732740373852552104400438346135145722912332015382719761 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10394273912513370569697197251104000824736256015209685456468474800763821763363468674100023181401917663480132384537026361150630001560332152562274296511616993577612876039151681535 rfl
  have hInt17 : (11798141421539796550835785338779350642310526470098245040535108332951397850619415108483025545281504831365029402640587579702732740373852552104400438346135145722912332015382719761 : Int) * 1099511627776 ≤ (879769701071 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4350714080754800483777215738255919556423608081191299887759011166825212922541387858371666949480117612406036684115567978710389130550608600446444056014727198422387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS005G017082F00AtanPositive.hi) = N3.frac (879769701071) 1099511627776 := root129_rup_cert (879769701071 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G017082F00AtanValue.lo = N3.frac (879769701069) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G017082F00AtanValue.hi = N3.frac (879769701071) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (879769701069 : Int) * 1099511627776 = (879769701069 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G017082F00AtanPositive.lo) = q11EdgeS005G017082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (879769701071 : Int) * 1099511627776 = (879769701071 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G017082F00AtanPositive.hi) = q11EdgeS005G017082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G017082F00 : EV := ⟨⟨((186368676387 : Rat) / 1099511627776), ((23296084549 : Rat) / 137438953472)⟩, ⟨((844486632071 : Rat) / 2199023255552), ((844486632073 : Rat) / 2199023255552)⟩, ⟨((879769701069 : Rat) / 1099511627776), ((879769701071 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G017082F00AtU_exact : edge q11EdgeS005G017082F00U q11EdgeS005G017082Y = q11EdgeS005G017082F00 := by
  refine q11Edge082_exact q11EdgeS005G017082F00U q11EdgeS005G017082Y q11EdgeS005G017082F00LogArgument q11EdgeS005G017082F00AtanArgument q11EdgeS005G017082F00LogValue q11EdgeS005G017082F00AtanValue q11EdgeS005G017082F00
    q11EdgeS005G017082F00LogArgument_exact q11EdgeS005G017082F00AtanArgument_exact q11EdgeS005G017082F00LogValue_exact q11EdgeS005G017082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F00U = N3.frac (4784627183265168758181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 4542244663422437845000 ≤ (4784627183265168758181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G017082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082F00LogValue.lo = N3.frac (844486632071) (1099511627776) := by simp only [q11EdgeS005G017082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082F00LogValue.hi = N3.frac (844486632073) (1099511627776) := by simp only [q11EdgeS005G017082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (844486632071 : Int) * (2199023255552 : Int) = (844486632071 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.lo) = N3.frac (844486632071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (844486632073 : Int) * (2199023255552 : Int) = (844486632073 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.hi) = N3.frac (844486632073) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082F00AtanValue.lo = N3.frac (879769701069) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082F00AtanValue.hi = N3.frac (879769701071) (1099511627776) := by simp only [q11EdgeS005G017082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((844486632071 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1354536623481 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.lo) - (1 : Rat)) = N3.frac (-1354536623481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4784627183265168758181 : Int) * (-1354536623481 : Int) * (9988501647272907764156271165440000 : Int) = (-6480952749435409478382141535448061 : Int) * 4542244663422437845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.lo) - (1 : Rat))) = N3.frac (-6480952749435409478382141535448061) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (879769701069 : Int) * (15607033823863918381494173696 : Int) = (12771901563968756722739296875 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082F00AtanValue.lo) = N3.frac (12771901563968756722739296875) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-6480952749435409478382141535448061 : Int) * 15607033823863918381494173696 + (12771901563968756722739296875 : Int) * 9988501647272907764156271165440000) * (9988501647272907764156271165440000 : Int) = (1693064251504594824171008464551939 : Int) * 9988501647272907764156271165440000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F00AtanValue.lo)) = N3.frac (1693064251504594824171008464551939) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((844486632073 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1354536623479 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1354536623479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4784627183265168758181 : Int) * (-1354536623479 : Int) * (9988501647272907764156271165440000 : Int) = (-6480952749425840224015611197931699 : Int) * 4542244663422437845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.hi) - (1 : Rat))) = N3.frac (-6480952749425840224015611197931699) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (879769701071 : Int) * (15607033823863918381494173696 : Int) = (12771901563997791370212265625 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082F00AtanValue.hi) = N3.frac (12771901563997791370212265625) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-6480952749425840224015611197931699 : Int) * 15607033823863918381494173696 + (12771901563997791370212265625 : Int) * 9988501647272907764156271165440000) * (9988501647272907764156271165440000 : Int) = (1693064251532746252920238802068301 : Int) * 9988501647272907764156271165440000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F00AtanValue.hi)) = N3.frac (1693064251532746252920238802068301) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9988501647272907764156271165440000 : Nat) := by decide +kernel
  have hInt79 : (186368676387 : Int) * 9988501647272907764156271165440000 ≤ (1693064251504594824171008464551939 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1693064251504594824171008464551939 : Int) * 1099511627776 < ((186368676387 : Int)+1) * 9988501647272907764156271165440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F00AtanValue.lo))) = N3.frac (186368676387) 1099511627776 := root129_rdn_cert (186368676387 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (9988501647272907764156271165440000 : Nat) := by decide +kernel
  have hInt83 : ((186368676392 : Int)-1) * 9988501647272907764156271165440000 < (1693064251532746252920238802068301 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1693064251532746252920238802068301 : Int) * 1099511627776 ≤ (186368676392 : Int) * 9988501647272907764156271165440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F00AtanValue.hi))) = N3.frac (186368676392) 1099511627776 := root129_rup_cert (186368676392 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082F00.g.lo = N3.frac (186368676387) (1099511627776) := by simp only [q11EdgeS005G017082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (186368676387 : Int) * 1099511627776 = (186368676387 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F00AtanValue.lo))) = q11EdgeS005G017082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082F00.g.hi = N3.frac (23296084549) (137438953472) := by simp only [q11EdgeS005G017082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (186368676392 : Int) * 137438953472 = (23296084549 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F00AtanValue.hi))) = q11EdgeS005G017082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082F00.l.lo = N3.frac (844486632071) (2199023255552) := by simp only [q11EdgeS005G017082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (844486632071 : Int) * 2199023255552 = (844486632071 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.lo) = q11EdgeS005G017082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082F00.l.hi = N3.frac (844486632073) (2199023255552) := by simp only [q11EdgeS005G017082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (844486632073 : Int) * 2199023255552 = (844486632073 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F00LogValue.hi) = q11EdgeS005G017082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082F00.a.lo = N3.frac (879769701069) (1099511627776) := by simp only [q11EdgeS005G017082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (879769701069 : Int) * 1099511627776 = (879769701069 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082F00AtanValue.lo = q11EdgeS005G017082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082F00.a.hi = N3.frac (879769701071) (1099511627776) := by simp only [q11EdgeS005G017082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (879769701071 : Int) * 1099511627776 = (879769701071 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082F00AtanValue.hi = q11EdgeS005G017082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082F00_exact : edge (q11EdgeS005G017082X + frequencyEdge 0) q11EdgeS005G017082Y = q11EdgeS005G017082F00 := by
  rw [q11EdgeS005G017082F00U_exact]
  exact q11EdgeS005G017082F00AtU_exact

end Li2Lean.P0.Q11Data
end
