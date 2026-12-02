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

def q11EdgeS005G017082P06U : Rat := ((-2028739811868488009319 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082P06LogArgument : Rat := ((25696860523577196000223085019748879430843761 : Rat) / 20631986582389615662979396202888244025000000)
def q11EdgeS005G017082P06AtanArgument : Rat := ((-2028739811868488009319 : Rat) / 4645543595675000000000)
theorem q11EdgeS005G017082P06U_exact : q11EdgeS005G017082X - pinnedEdge 6 = q11EdgeS005G017082P06U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 32 - (32 : Int) * 4542244663422437845000) * (4542244663422437845000 : Int) = (-2028739811868488009319 : Int) * 4542244663422437845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X - pinnedEdge 6) = N3.frac (-2028739811868488009319) (4542244663422437845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082P06U = N3.frac (-2028739811868488009319) (4542244663422437845000) := by simp only [q11EdgeS005G017082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2028739811868488009319 : Int) * 4542244663422437845000 = (-2028739811868488009319 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X - pinnedEdge 6) = q11EdgeS005G017082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082P06LogArgument_exact : q11EdgeS005G017082P06U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082P06LogArgument := by
  have hBridge1 : q11EdgeS005G017082P06U = N3.frac (-2028739811868488009319) (4542244663422437845000) := by simp only [q11EdgeS005G017082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2028739811868488009319 : Int) * (-2028739811868488009319 : Int) * (20631986582389615662979396202888244025000000 : Int) = (4115785224260188121517460019748879430843761 : Int) * 4542244663422437845000 * 4542244663422437845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P06U * q11EdgeS005G017082P06U) = N3.frac (4115785224260188121517460019748879430843761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06U ^ 2) = (q11EdgeS005G017082P06U * q11EdgeS005G017082P06U) := pow_two q11EdgeS005G017082P06U
  have hBridge8 : (q11EdgeS005G017082P06U ^ 2) = N3.frac (4115785224260188121517460019748879430843761) (20631986582389615662979396202888244025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4115785224260188121517460019748879430843761 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 20631986582389615662979396202888244025000000) * (20631986582389615662979396202888244025000000 : Int) = (25696860523577196000223085019748879430843761 : Int) * 20631986582389615662979396202888244025000000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082P06U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (25696860523577196000223085019748879430843761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082P06LogArgument = N3.frac (25696860523577196000223085019748879430843761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25696860523577196000223085019748879430843761 : Int) * 20631986582389615662979396202888244025000000 = (25696860523577196000223085019748879430843761 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082P06U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082P06AtanArgument_exact : q11EdgeS005G017082P06U / q11EdgeS005G017082Y = q11EdgeS005G017082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G017082P06U = N3.frac (-2028739811868488009319) (4542244663422437845000) := by simp only [q11EdgeS005G017082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2028739811868488009319 : Int) * 908448932684487569 * (4645543595675000000000 : Int) = (-2028739811868488009319 : Int) * 4542244663422437845000 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P06U / q11EdgeS005G017082Y) = N3.frac (-2028739811868488009319) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082P06AtanArgument = N3.frac (-2028739811868488009319) (4645543595675000000000) := by simp only [q11EdgeS005G017082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2028739811868488009319 : Int) * 4645543595675000000000 = (-2028739811868488009319 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P06U / q11EdgeS005G017082Y) = q11EdgeS005G017082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082P06LogK : Int := 0
def q11EdgeS005G017082P06LogDown : Rat := ((342356719143 : Rat) / 274877906944)
def q11EdgeS005G017082P06LogUp : Rat := ((1369426876573 : Rat) / 1099511627776)
def q11EdgeS005G017082P06LogY : Rat := ((67478812199 : Rat) / 617234626087)
theorem q11EdgeS005G017082P06LogK_exact : logRed q11EdgeS005G017082P06LogArgument = q11EdgeS005G017082P06LogK := by
  have hBridge1 : q11EdgeS005G017082P06LogArgument = N3.frac (25696860523577196000223085019748879430843761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20631986582389615662979396202888244025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4092459441186260830270584972946757462122159 : Int) * 25696860523577196000223085019748879430843761 + (5097102939584206554851324781387332313846521 : Int) * 20631986582389615662979396202888244025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082P06LogArgument.num = (25696860523577196000223085019748879430843761 : Int) ∧ q11EdgeS005G017082P06LogArgument.den = (20631986582389615662979396202888244025000000 : Nat) := N3.canonical hInt2 (-4092459441186260830270584972946757462122159) (5097102939584206554851324781387332313846521) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25696860523577196000223085019748879430843761 := by decide +kernel
  have hInt6 : (25696860523577196000223085019748879430843761 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 25696860523577196000223085019748879430843761 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (25696860523577196000223085019748879430843761 : Int) * 1 * (41263973164779231325958792405776488050000000 : Int) = (25696860523577196000223085019748879430843761 : Int) * 20631986582389615662979396202888244025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P06LogArgument / pow2z (1 : Int)) = N3.frac (25696860523577196000223085019748879430843761) (41263973164779231325958792405776488050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (25696860523577196000223085019748879430843761 : Int) * 3 ≤ (4 : Int) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (41263973164779231325958792405776488050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (25696860523577196000223085019748879430843761 : Int) * 3 < (2 : Int) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G017082P06LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25696860523577196000223085019748879430843761 : Int) - (Nat.log2 20631986582389615662979396202888244025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G017082P06LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G017082P06LogDown_exact : rdn (q11EdgeS005G017082P06LogArgument / pow2z q11EdgeS005G017082P06LogK) = q11EdgeS005G017082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P06LogArgument = N3.frac (25696860523577196000223085019748879430843761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25696860523577196000223085019748879430843761 : Int) * 1 * (20631986582389615662979396202888244025000000 : Int) = (25696860523577196000223085019748879430843761 : Int) * 20631986582389615662979396202888244025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P06LogArgument / pow2z q11EdgeS005G017082P06LogK) = N3.frac (25696860523577196000223085019748879430843761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20631986582389615662979396202888244025000000 : Nat) := by decide +kernel
  have hInt17 : (1369426876572 : Int) * 20631986582389615662979396202888244025000000 ≤ (25696860523577196000223085019748879430843761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (25696860523577196000223085019748879430843761 : Int) * 1099511627776 < ((1369426876572 : Int)+1) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082P06LogArgument / pow2z q11EdgeS005G017082P06LogK)) = N3.frac (1369426876572) 1099511627776 := root129_rdn_cert (1369426876572 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P06LogDown = N3.frac (342356719143) (274877906944) := by simp only [q11EdgeS005G017082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1369426876572 : Int) * 274877906944 = (342356719143 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082P06LogArgument / pow2z q11EdgeS005G017082P06LogK)) = q11EdgeS005G017082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P06LogUp_exact : rup (q11EdgeS005G017082P06LogArgument / pow2z q11EdgeS005G017082P06LogK) = q11EdgeS005G017082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P06LogArgument = N3.frac (25696860523577196000223085019748879430843761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25696860523577196000223085019748879430843761 : Int) * 1 * (20631986582389615662979396202888244025000000 : Int) = (25696860523577196000223085019748879430843761 : Int) * 20631986582389615662979396202888244025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P06LogArgument / pow2z q11EdgeS005G017082P06LogK) = N3.frac (25696860523577196000223085019748879430843761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20631986582389615662979396202888244025000000 : Nat) := by decide +kernel
  have hInt17 : ((1369426876573 : Int)-1) * 20631986582389615662979396202888244025000000 < (25696860523577196000223085019748879430843761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (25696860523577196000223085019748879430843761 : Int) * 1099511627776 ≤ (1369426876573 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082P06LogArgument / pow2z q11EdgeS005G017082P06LogK)) = N3.frac (1369426876573) 1099511627776 := root129_rup_cert (1369426876573 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P06LogUp = N3.frac (1369426876573) (1099511627776) := by simp only [q11EdgeS005G017082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1369426876573 : Int) * 1099511627776 = (1369426876573 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082P06LogArgument / pow2z q11EdgeS005G017082P06LogK)) = q11EdgeS005G017082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P06LogY_exact : logCoordinate q11EdgeS005G017082P06LogDown = q11EdgeS005G017082P06LogY := by
  have hBridge1 : q11EdgeS005G017082P06LogDown = N3.frac (342356719143) (274877906944) := by simp only [q11EdgeS005G017082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((342356719143 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (67478812199 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082P06LogDown - (1 : Rat)) = N3.frac (67478812199) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((342356719143 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (617234626087 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P06LogDown + (1 : Rat)) = N3.frac (617234626087) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67478812199 : Int) * 274877906944 * (617234626087 : Int) = (67478812199 : Int) * 274877906944 * (617234626087 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082P06LogDown - (1 : Rat)) / (q11EdgeS005G017082P06LogDown + (1 : Rat))) = N3.frac (67478812199) (617234626087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082P06LogDown = ((q11EdgeS005G017082P06LogDown - (1 : Rat)) / (q11EdgeS005G017082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082P06LogDown = N3.frac (67478812199) (617234626087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67478812199 : Int) * 617234626087 = (67478812199 : Int) * 617234626087 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082P06LogDown = q11EdgeS005G017082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082P06LogH0 : Rat := ((27921920405320611016194243055249063414291756232999278963752094911368409648108013928656262983028186613657409920114311182252 : Rat) / 27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785)
def q11EdgeS005G017082P06LogH1 : Rat := ((24508353441725160401434240622954350236093519442689815788938787107845368571418034244156601568255267 : Rat) / 72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265)
def q11EdgeS005G017082P06LogH2 : Rat := ((38651047954781212027570103234363163817267351182884291559432988608628393312 : Rat) / 191604157196301182177903234258664778779556208909672912536310579114776276185)
def q11EdgeS005G017082P06LogH3 : Rat := ((14504204936293096727353986551149524969367302233615 : Rat) / 100585264066692571270726490479125357382215615620373)
def q11EdgeS005G017082P06LogH4 : Rat := ((4231744930910436911187668 : Rat) / 37716879780435111392225331)
def q11EdgeS005G017082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P06LogP1 : Rat := ((4553390095787911215601 : Rat) / 380978583640758700931569)
def q11EdgeS005G017082P06LogP2 : Rat := ((20733361364419443275334809827859845505791201 : Rat) / 145144681192918573262231587992965883668420801761)
def q11EdgeS005G017082P06LogP3 : Rat := ((94407082289139226391458412379594390526039132200278096865199726801 : Rat) / 55297015063867585044127917534968190123970045861377463935443168575693009)
def q11EdgeS005G017082P06LogP4 : Rat := ((429872273467600878494608653159697216320072187429834053007067243303693780272429009022401 : Rat) / 21066978478593970587461042284259943428891324462033267968931997494606642133145008152818060701121)
def q11EdgeS005G017082P06LogP5 : Rat := ((1957376152461206329091672459862438360826719471219833817549996611256497357120946044901178879961910768549678001 : Rat) / 8026067622365076509251779952945516792097105567814370473342498807151165173871103538236509563541929102826948491982588849)
def q11EdgeS005G017082P06LogP6 : Rat := ((8912697186348305394311449112471406392752768141714943270268026934465926847876730910541061577658979450016678099419469048525037693601 : Rat) / 3057759874973598620476902655068710117638462787145143039863670871748230652643291222217557792967908823165612995708266753444742600247464611474081)
theorem q11EdgeS005G017082P06LogH6_exact : hsum (q11EdgeS005G017082P06LogY ^ 2) 6 0 = q11EdgeS005G017082P06LogH6 := by
  have hBridge1 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge8 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082P06LogH5_exact : hsum (q11EdgeS005G017082P06LogY ^ 2) 5 1 = q11EdgeS005G017082P06LogH5 := by
  have hBridge1 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge8 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4553390095787911215601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 380978583640758700931569 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH6)) = q11EdgeS005G017082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P06LogY ^ 2) 5 0 q11EdgeS005G017082P06LogH6 q11EdgeS005G017082P06LogH5 q11EdgeS005G017082P06LogH6_exact hBridge32
theorem q11EdgeS005G017082P06LogH4_exact : hsum (q11EdgeS005G017082P06LogY ^ 2) 4 2 = q11EdgeS005G017082P06LogH4 := by
  have hBridge1 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge8 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P06LogH4 = N3.frac (4231744930910436911187668) (37716879780435111392225331) := by simp only [q11EdgeS005G017082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4190764420048345710247259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4553390095787911215601 : Int) * (1 : Int) * (4190764420048345710247259 : Int) = (4553390095787911215601 : Int) * 380978583640758700931569 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH5) = N3.frac (4553390095787911215601) (4190764420048345710247259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4190764420048345710247259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37716879780435111392225331 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4190764420048345710247259 + (4553390095787911215601 : Int) * 9) * (37716879780435111392225331 : Int) = (4231744930910436911187668 : Int) * 9 * 4190764420048345710247259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH5)) = N3.frac (4231744930910436911187668) (37716879780435111392225331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37716879780435111392225331 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37716879780435111392225331 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4231744930910436911187668 : Int) * 37716879780435111392225331 = (4231744930910436911187668 : Int) * 37716879780435111392225331 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH5)) = q11EdgeS005G017082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P06LogY ^ 2) 4 1 q11EdgeS005G017082P06LogH5 q11EdgeS005G017082P06LogH4 q11EdgeS005G017082P06LogH5_exact hBridge32
theorem q11EdgeS005G017082P06LogH3_exact : hsum (q11EdgeS005G017082P06LogY ^ 2) 3 3 = q11EdgeS005G017082P06LogH3 := by
  have hBridge1 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge8 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P06LogH3 = N3.frac (14504204936293096727353986551149524969367302233615) (100585264066692571270726490479125357382215615620373) := by simp only [q11EdgeS005G017082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P06LogH4 = N3.frac (4231744930910436911187668) (37716879780435111392225331) := by simp only [q11EdgeS005G017082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37716879780435111392225331 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14369323438098938752960927211303622483173659374339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4553390095787911215601 : Int) * (4231744930910436911187668 : Int) * (14369323438098938752960927211303622483173659374339 : Int) = (19268785456308282056151334263700355170520408468 : Int) * 380978583640758700931569 * 37716879780435111392225331 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH4) = N3.frac (19268785456308282056151334263700355170520408468) (14369323438098938752960927211303622483173659374339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14369323438098938752960927211303622483173659374339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100585264066692571270726490479125357382215615620373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14369323438098938752960927211303622483173659374339 + (19268785456308282056151334263700355170520408468 : Int) * 7) * (100585264066692571270726490479125357382215615620373 : Int) = (14504204936293096727353986551149524969367302233615 : Int) * 7 * 14369323438098938752960927211303622483173659374339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH4)) = N3.frac (14504204936293096727353986551149524969367302233615) (100585264066692571270726490479125357382215615620373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100585264066692571270726490479125357382215615620373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (100585264066692571270726490479125357382215615620373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14504204936293096727353986551149524969367302233615 : Int) * 100585264066692571270726490479125357382215615620373 = (14504204936293096727353986551149524969367302233615 : Int) * 100585264066692571270726490479125357382215615620373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH4)) = q11EdgeS005G017082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P06LogY ^ 2) 3 2 q11EdgeS005G017082P06LogH4 q11EdgeS005G017082P06LogH3 q11EdgeS005G017082P06LogH4_exact hBridge32
theorem q11EdgeS005G017082P06LogH2_exact : hsum (q11EdgeS005G017082P06LogY ^ 2) 2 4 = q11EdgeS005G017082P06LogH2 := by
  have hBridge1 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge8 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P06LogH2 = N3.frac (38651047954781212027570103234363163817267351182884291559432988608628393312) (191604157196301182177903234258664778779556208909672912536310579114776276185) := by simp only [q11EdgeS005G017082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P06LogH3 = N3.frac (14504204936293096727353986551149524969367302233615) (100585264066692571270726490479125357382215615620373) := by simp only [q11EdgeS005G017082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (100585264066692571270726490479125357382215615620373 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38320831439260236435580646851732955755911241781934582507262115822955255237 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4553390095787911215601 : Int) * (14504204936293096727353986551149524969367302233615 : Int) * (38320831439260236435580646851732955755911241781934582507262115822955255237 : Int) = (66043303104195118397891276526041612271221880189941810434174557134627615 : Int) * 380978583640758700931569 * 100585264066692571270726490479125357382215615620373 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH3) = N3.frac (66043303104195118397891276526041612271221880189941810434174557134627615) (38320831439260236435580646851732955755911241781934582507262115822955255237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38320831439260236435580646851732955755911241781934582507262115822955255237 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (191604157196301182177903234258664778779556208909672912536310579114776276185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38320831439260236435580646851732955755911241781934582507262115822955255237 + (66043303104195118397891276526041612271221880189941810434174557134627615 : Int) * 5) * (191604157196301182177903234258664778779556208909672912536310579114776276185 : Int) = (38651047954781212027570103234363163817267351182884291559432988608628393312 : Int) * 5 * 38320831439260236435580646851732955755911241781934582507262115822955255237 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH3)) = N3.frac (38651047954781212027570103234363163817267351182884291559432988608628393312) (191604157196301182177903234258664778779556208909672912536310579114776276185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191604157196301182177903234258664778779556208909672912536310579114776276185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (191604157196301182177903234258664778779556208909672912536310579114776276185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38651047954781212027570103234363163817267351182884291559432988608628393312 : Int) * 191604157196301182177903234258664778779556208909672912536310579114776276185 = (38651047954781212027570103234363163817267351182884291559432988608628393312 : Int) * 191604157196301182177903234258664778779556208909672912536310579114776276185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH3)) = q11EdgeS005G017082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P06LogY ^ 2) 2 3 q11EdgeS005G017082P06LogH3 q11EdgeS005G017082P06LogH2 q11EdgeS005G017082P06LogH3_exact hBridge32
theorem q11EdgeS005G017082P06LogH1_exact : hsum (q11EdgeS005G017082P06LogY ^ 2) 1 5 = q11EdgeS005G017082P06LogH1 := by
  have hBridge1 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge8 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P06LogH1 = N3.frac (24508353441725160401434240622954350236093519442689815788938787107845368571418034244156601568255267) (72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265) := by simp only [q11EdgeS005G017082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P06LogH2 = N3.frac (38651047954781212027570103234363163817267351182884291559432988608628393312) (191604157196301182177903234258664778779556208909672912536310579114776276185) := by simp only [q11EdgeS005G017082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (191604157196301182177903234258664778779556208909672912536310579114776276185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4553390095787911215601 : Int) * (38651047954781212027570103234363163817267351182884291559432988608628393312 : Int) * (72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 : Int) = (175993298949124372916736784634115575724039689041391284822330001574696907635549827651741458460512 : Int) * 380978583640758700931569 * 191604157196301182177903234258664778779556208909672912536310579114776276185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH2) = N3.frac (175993298949124372916736784634115575724039689041391284822330001574696907635549827651741458460512) (72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 + (175993298949124372916736784634115575724039689041391284822330001574696907635549827651741458460512 : Int) * 3) * (72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 : Int) = (24508353441725160401434240622954350236093519442689815788938787107845368571418034244156601568255267 : Int) * 3 * 72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH2)) = N3.frac (24508353441725160401434240622954350236093519442689815788938787107845368571418034244156601568255267) (72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24508353441725160401434240622954350236093519442689815788938787107845368571418034244156601568255267 : Int) * 72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 = (24508353441725160401434240622954350236093519442689815788938787107845368571418034244156601568255267 : Int) * 72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH2)) = q11EdgeS005G017082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P06LogY ^ 2) 1 4 q11EdgeS005G017082P06LogH2 q11EdgeS005G017082P06LogH1 q11EdgeS005G017082P06LogH2_exact hBridge32
theorem q11EdgeS005G017082P06LogH0_exact : hsum (q11EdgeS005G017082P06LogY ^ 2) 0 6 = q11EdgeS005G017082P06LogH0 := by
  have hBridge1 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge8 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P06LogH0 = N3.frac (27921920405320611016194243055249063414291756232999278963752094911368409648108013928656262983028186613657409920114311182252) (27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785) := by simp only [q11EdgeS005G017082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P06LogH1 = N3.frac (24508353441725160401434240622954350236093519442689815788938787107845368571418034244156601568255267) (72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265) := by simp only [q11EdgeS005G017082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4553390095787911215601 : Int) * (24508353441725160401434240622954350236093519442689815788938787107845368571418034244156601568255267 : Int) * (27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 : Int) = (111596093825620911636825518292847729675285440522485273620336544589622320644640168666757345355402272362033395394640820467 : Int) * 380978583640758700931569 * 72997080428328108085552511514960703981108439260945273512349371318812014991347453249514580329384265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH1) = N3.frac (111596093825620911636825518292847729675285440522485273620336544589622320644640168666757345355402272362033395394640820467) (27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 + (111596093825620911636825518292847729675285440522485273620336544589622320644640168666757345355402272362033395394640820467 : Int) * 1) * (27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 : Int) = (27921920405320611016194243055249063414291756232999278963752094911368409648108013928656262983028186613657409920114311182252 : Int) * 1 * 27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH1)) = N3.frac (27921920405320611016194243055249063414291756232999278963752094911368409648108013928656262983028186613657409920114311182252) (27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27921920405320611016194243055249063414291756232999278963752094911368409648108013928656262983028186613657409920114311182252 : Int) * 27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 = (27921920405320611016194243055249063414291756232999278963752094911368409648108013928656262983028186613657409920114311182252 : Int) * 27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P06LogY ^ 2) * q11EdgeS005G017082P06LogH1)) = q11EdgeS005G017082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P06LogY ^ 2) 0 5 q11EdgeS005G017082P06LogH1 q11EdgeS005G017082P06LogH0 q11EdgeS005G017082P06LogH1_exact hBridge32
theorem q11EdgeS005G017082P06LogP0_exact : (q11EdgeS005G017082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P06LogP0 := by
  have hBridge1 : q11EdgeS005G017082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082P06LogP1_exact : (q11EdgeS005G017082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P06LogP1 := by
  have hBridge1 : q11EdgeS005G017082P06LogP1 = N3.frac (4553390095787911215601) (380978583640758700931569) := by simp only [q11EdgeS005G017082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge10 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4553390095787911215601 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 1 * 380978583640758700931569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P06LogP0 * (q11EdgeS005G017082P06LogY ^ 2)) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4553390095787911215601 : Int) * 380978583640758700931569 = (4553390095787911215601 : Int) * 380978583640758700931569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P06LogP0 * (q11EdgeS005G017082P06LogY ^ 2)) = q11EdgeS005G017082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P06LogY ^ 2) 0 q11EdgeS005G017082P06LogP0 q11EdgeS005G017082P06LogP1 q11EdgeS005G017082P06LogP0_exact hBridge19
theorem q11EdgeS005G017082P06LogP2_exact : (q11EdgeS005G017082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P06LogP2 := by
  have hBridge1 : q11EdgeS005G017082P06LogP2 = N3.frac (20733361364419443275334809827859845505791201) (145144681192918573262231587992965883668420801761) := by simp only [q11EdgeS005G017082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P06LogP1 = N3.frac (4553390095787911215601) (380978583640758700931569) := by simp only [q11EdgeS005G017082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge10 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge9.trans hBridge8
  have hInt11 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (145144681192918573262231587992965883668420801761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4553390095787911215601 : Int) * (4553390095787911215601 : Int) * (145144681192918573262231587992965883668420801761 : Int) = (20733361364419443275334809827859845505791201 : Int) * 380978583640758700931569 * 380978583640758700931569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P06LogP1 * (q11EdgeS005G017082P06LogY ^ 2)) = N3.frac (20733361364419443275334809827859845505791201) (145144681192918573262231587992965883668420801761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145144681192918573262231587992965883668420801761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (145144681192918573262231587992965883668420801761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20733361364419443275334809827859845505791201 : Int) * 145144681192918573262231587992965883668420801761 = (20733361364419443275334809827859845505791201 : Int) * 145144681192918573262231587992965883668420801761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P06LogP1 * (q11EdgeS005G017082P06LogY ^ 2)) = q11EdgeS005G017082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P06LogY ^ 2) 1 q11EdgeS005G017082P06LogP1 q11EdgeS005G017082P06LogP2 q11EdgeS005G017082P06LogP1_exact hBridge19
theorem q11EdgeS005G017082P06LogP3_exact : (q11EdgeS005G017082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P06LogP3 := by
  have hBridge1 : q11EdgeS005G017082P06LogP3 = N3.frac (94407082289139226391458412379594390526039132200278096865199726801) (55297015063867585044127917534968190123970045861377463935443168575693009) := by simp only [q11EdgeS005G017082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P06LogP2 = N3.frac (20733361364419443275334809827859845505791201) (145144681192918573262231587992965883668420801761) := by simp only [q11EdgeS005G017082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge10 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge9.trans hBridge8
  have hInt11 : (145144681192918573262231587992965883668420801761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (55297015063867585044127917534968190123970045861377463935443168575693009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20733361364419443275334809827859845505791201 : Int) * (4553390095787911215601 : Int) * (55297015063867585044127917534968190123970045861377463935443168575693009 : Int) = (94407082289139226391458412379594390526039132200278096865199726801 : Int) * 145144681192918573262231587992965883668420801761 * 380978583640758700931569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P06LogP2 * (q11EdgeS005G017082P06LogY ^ 2)) = N3.frac (94407082289139226391458412379594390526039132200278096865199726801) (55297015063867585044127917534968190123970045861377463935443168575693009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55297015063867585044127917534968190123970045861377463935443168575693009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (55297015063867585044127917534968190123970045861377463935443168575693009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (94407082289139226391458412379594390526039132200278096865199726801 : Int) * 55297015063867585044127917534968190123970045861377463935443168575693009 = (94407082289139226391458412379594390526039132200278096865199726801 : Int) * 55297015063867585044127917534968190123970045861377463935443168575693009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P06LogP2 * (q11EdgeS005G017082P06LogY ^ 2)) = q11EdgeS005G017082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P06LogY ^ 2) 2 q11EdgeS005G017082P06LogP2 q11EdgeS005G017082P06LogP3 q11EdgeS005G017082P06LogP2_exact hBridge19
theorem q11EdgeS005G017082P06LogP4_exact : (q11EdgeS005G017082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P06LogP4 := by
  have hBridge1 : q11EdgeS005G017082P06LogP4 = N3.frac (429872273467600878494608653159697216320072187429834053007067243303693780272429009022401) (21066978478593970587461042284259943428891324462033267968931997494606642133145008152818060701121) := by simp only [q11EdgeS005G017082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P06LogP3 = N3.frac (94407082289139226391458412379594390526039132200278096865199726801) (55297015063867585044127917534968190123970045861377463935443168575693009) := by simp only [q11EdgeS005G017082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge10 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge9.trans hBridge8
  have hInt11 : (55297015063867585044127917534968190123970045861377463935443168575693009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21066978478593970587461042284259943428891324462033267968931997494606642133145008152818060701121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (94407082289139226391458412379594390526039132200278096865199726801 : Int) * (4553390095787911215601 : Int) * (21066978478593970587461042284259943428891324462033267968931997494606642133145008152818060701121 : Int) = (429872273467600878494608653159697216320072187429834053007067243303693780272429009022401 : Int) * 55297015063867585044127917534968190123970045861377463935443168575693009 * 380978583640758700931569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P06LogP3 * (q11EdgeS005G017082P06LogY ^ 2)) = N3.frac (429872273467600878494608653159697216320072187429834053007067243303693780272429009022401) (21066978478593970587461042284259943428891324462033267968931997494606642133145008152818060701121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21066978478593970587461042284259943428891324462033267968931997494606642133145008152818060701121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21066978478593970587461042284259943428891324462033267968931997494606642133145008152818060701121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (429872273467600878494608653159697216320072187429834053007067243303693780272429009022401 : Int) * 21066978478593970587461042284259943428891324462033267968931997494606642133145008152818060701121 = (429872273467600878494608653159697216320072187429834053007067243303693780272429009022401 : Int) * 21066978478593970587461042284259943428891324462033267968931997494606642133145008152818060701121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P06LogP3 * (q11EdgeS005G017082P06LogY ^ 2)) = q11EdgeS005G017082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P06LogY ^ 2) 3 q11EdgeS005G017082P06LogP3 q11EdgeS005G017082P06LogP4 q11EdgeS005G017082P06LogP3_exact hBridge19
theorem q11EdgeS005G017082P06LogP5_exact : (q11EdgeS005G017082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P06LogP5 := by
  have hBridge1 : q11EdgeS005G017082P06LogP5 = N3.frac (1957376152461206329091672459862438360826719471219833817549996611256497357120946044901178879961910768549678001) (8026067622365076509251779952945516792097105567814370473342498807151165173871103538236509563541929102826948491982588849) := by simp only [q11EdgeS005G017082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P06LogP4 = N3.frac (429872273467600878494608653159697216320072187429834053007067243303693780272429009022401) (21066978478593970587461042284259943428891324462033267968931997494606642133145008152818060701121) := by simp only [q11EdgeS005G017082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge10 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge9.trans hBridge8
  have hInt11 : (21066978478593970587461042284259943428891324462033267968931997494606642133145008152818060701121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8026067622365076509251779952945516792097105567814370473342498807151165173871103538236509563541929102826948491982588849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (429872273467600878494608653159697216320072187429834053007067243303693780272429009022401 : Int) * (4553390095787911215601 : Int) * (8026067622365076509251779952945516792097105567814370473342498807151165173871103538236509563541929102826948491982588849 : Int) = (1957376152461206329091672459862438360826719471219833817549996611256497357120946044901178879961910768549678001 : Int) * 21066978478593970587461042284259943428891324462033267968931997494606642133145008152818060701121 * 380978583640758700931569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P06LogP4 * (q11EdgeS005G017082P06LogY ^ 2)) = N3.frac (1957376152461206329091672459862438360826719471219833817549996611256497357120946044901178879961910768549678001) (8026067622365076509251779952945516792097105567814370473342498807151165173871103538236509563541929102826948491982588849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8026067622365076509251779952945516792097105567814370473342498807151165173871103538236509563541929102826948491982588849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8026067622365076509251779952945516792097105567814370473342498807151165173871103538236509563541929102826948491982588849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1957376152461206329091672459862438360826719471219833817549996611256497357120946044901178879961910768549678001 : Int) * 8026067622365076509251779952945516792097105567814370473342498807151165173871103538236509563541929102826948491982588849 = (1957376152461206329091672459862438360826719471219833817549996611256497357120946044901178879961910768549678001 : Int) * 8026067622365076509251779952945516792097105567814370473342498807151165173871103538236509563541929102826948491982588849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P06LogP4 * (q11EdgeS005G017082P06LogY ^ 2)) = q11EdgeS005G017082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P06LogY ^ 2) 4 q11EdgeS005G017082P06LogP4 q11EdgeS005G017082P06LogP5 q11EdgeS005G017082P06LogP4_exact hBridge19
theorem q11EdgeS005G017082P06LogP6_exact : (q11EdgeS005G017082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P06LogP6 := by
  have hBridge1 : q11EdgeS005G017082P06LogP6 = N3.frac (8912697186348305394311449112471406392752768141714943270268026934465926847876730910541061577658979450016678099419469048525037693601) (3057759874973598620476902655068710117638462787145143039863670871748230652643291222217557792967908823165612995708266753444742600247464611474081) := by simp only [q11EdgeS005G017082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P06LogP5 = N3.frac (1957376152461206329091672459862438360826719471219833817549996611256497357120946044901178879961910768549678001) (8026067622365076509251779952945516792097105567814370473342498807151165173871103538236509563541929102826948491982588849) := by simp only [q11EdgeS005G017082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge10 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge9.trans hBridge8
  have hInt11 : (8026067622365076509251779952945516792097105567814370473342498807151165173871103538236509563541929102826948491982588849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3057759874973598620476902655068710117638462787145143039863670871748230652643291222217557792967908823165612995708266753444742600247464611474081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1957376152461206329091672459862438360826719471219833817549996611256497357120946044901178879961910768549678001 : Int) * (4553390095787911215601 : Int) * (3057759874973598620476902655068710117638462787145143039863670871748230652643291222217557792967908823165612995708266753444742600247464611474081 : Int) = (8912697186348305394311449112471406392752768141714943270268026934465926847876730910541061577658979450016678099419469048525037693601 : Int) * 8026067622365076509251779952945516792097105567814370473342498807151165173871103538236509563541929102826948491982588849 * 380978583640758700931569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P06LogP5 * (q11EdgeS005G017082P06LogY ^ 2)) = N3.frac (8912697186348305394311449112471406392752768141714943270268026934465926847876730910541061577658979450016678099419469048525037693601) (3057759874973598620476902655068710117638462787145143039863670871748230652643291222217557792967908823165612995708266753444742600247464611474081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3057759874973598620476902655068710117638462787145143039863670871748230652643291222217557792967908823165612995708266753444742600247464611474081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3057759874973598620476902655068710117638462787145143039863670871748230652643291222217557792967908823165612995708266753444742600247464611474081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8912697186348305394311449112471406392752768141714943270268026934465926847876730910541061577658979450016678099419469048525037693601 : Int) * 3057759874973598620476902655068710117638462787145143039863670871748230652643291222217557792967908823165612995708266753444742600247464611474081 = (8912697186348305394311449112471406392752768141714943270268026934465926847876730910541061577658979450016678099419469048525037693601 : Int) * 3057759874973598620476902655068710117638462787145143039863670871748230652643291222217557792967908823165612995708266753444742600247464611474081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P06LogP5 * (q11EdgeS005G017082P06LogY ^ 2)) = q11EdgeS005G017082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P06LogY ^ 2) 5 q11EdgeS005G017082P06LogP5 q11EdgeS005G017082P06LogP6 q11EdgeS005G017082P06LogP5_exact hBridge19
def q11EdgeS005G017082P06LogPositive : QI := ⟨((60342904457 : Rat) / 274877906944), ((241371617831 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G017082P06LogPositive_exact : logPos q11EdgeS005G017082P06LogArgument q11EdgeS005G017082P06LogK = q11EdgeS005G017082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082P06LogArgument q11EdgeS005G017082P06LogK q11EdgeS005G017082P06LogDown q11EdgeS005G017082P06LogUp q11EdgeS005G017082P06LogY q11EdgeS005G017082P06LogH0 q11EdgeS005G017082P06LogP6 q11EdgeS005G017082P06LogPositive
    q11EdgeS005G017082P06LogDown_exact q11EdgeS005G017082P06LogUp_exact q11EdgeS005G017082P06LogY_exact q11EdgeS005G017082P06LogH0_exact q11EdgeS005G017082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P06LogDown = N3.frac (342356719143) (274877906944) := by simp only [q11EdgeS005G017082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P06LogUp = N3.frac (1369426876573) (1099511627776) := by simp only [q11EdgeS005G017082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P06LogY = N3.frac (67478812199) (617234626087) := by simp only [q11EdgeS005G017082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082P06LogH0 = N3.frac (27921920405320611016194243055249063414291756232999278963752094911368409648108013928656262983028186613657409920114311182252) (27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785) := by simp only [q11EdgeS005G017082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P06LogP6 = N3.frac (8912697186348305394311449112471406392752768141714943270268026934465926847876730910541061577658979450016678099419469048525037693601) (3057759874973598620476902655068710117638462787145143039863670871748230652643291222217557792967908823165612995708266753444742600247464611474081) := by simp only [q11EdgeS005G017082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (342356719143 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (617234626087 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 617234626087 ≤ (67478812199 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G017082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (67478812199 : Int) * (27921920405320611016194243055249063414291756232999278963752094911368409648108013928656262983028186613657409920114311182252 : Int) * (17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295 : Int) = (1884138023266055471145701874830111531303635151440446031697438940917052464745980347558672154256914528826514132524153196879428369892148 : Int) * 617234626087 * 27810324311494990104557417536956215684616470792476793690131758366778787327463373759989505637672784341295376524719670361785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogH0) = N3.frac (1884138023266055471145701874830111531303635151440446031697438940917052464745980347558672154256914528826514132524153196879428369892148) (17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1884138023266055471145701874830111531303635151440446031697438940917052464745980347558672154256914528826514132524153196879428369892148 : Int) * (17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295 : Int) = (3768276046532110942291403749660223062607270302880892063394877881834104929491960695117344308513829057653028265048306393758856739784296 : Int) * 1 * 17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogH0)) = N3.frac (3768276046532110942291403749660223062607270302880892063394877881834104929491960695117344308513829057653028265048306393758856739784296) (17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3057759874973598620476902655068710117638462787145143039863670871748230652643291222217557792967908823165612995708266753444742600247464611474081 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1887355273093161013506880031921232824753970361872996234408383425978752478888113835734503511308860160456935341082139965297319118079703933132969115926951047 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (67478812199 : Int) * (8912697186348305394311449112471406392752768141714943270268026934465926847876730910541061577658979450016678099419469048525037693601 : Int) * (1887355273093161013506880031921232824753970361872996234408383425978752478888113835734503511308860160456935341082139965297319118079703933132969115926951047 : Int) = (601418219624153006304640917576003260733972076072172874726355089905099958132345967014458563676944928373675728888562602849714236475897983038599 : Int) * 617234626087 * 3057759874973598620476902655068710117638462787145143039863670871748230652643291222217557792967908823165612995708266753444742600247464611474081 := by decide +kernel
  have hBridge31 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogP6) = N3.frac (601418219624153006304640917576003260733972076072172874726355089905099958132345967014458563676944928373675728888562602849714236475897983038599) (1887355273093161013506880031921232824753970361872996234408383425978752478888113835734503511308860160456935341082139965297319118079703933132969115926951047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (617234626087 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (67478812199 : Int) * (67478812199 : Int) * (380978583640758700931569 : Int) = (4553390095787911215601 : Int) * 617234626087 * 617234626087 := by decide +kernel
  have hBridge36 : (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) = N3.frac (4553390095787911215601) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G017082P06LogY ^ 2) = (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogY) := pow_two q11EdgeS005G017082P06LogY
  have hBridge38 : (q11EdgeS005G017082P06LogY ^ 2) = N3.frac (4553390095787911215601) (380978583640758700931569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 380978583640758700931569 - (4553390095787911215601 : Int) * 1) * (380978583640758700931569 : Int) = (376425193544970789715968 : Int) * 1 * 380978583640758700931569 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G017082P06LogY ^ 2)) = N3.frac (376425193544970789715968) (380978583640758700931569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1887355273093161013506880031921232824753970361872996234408383425978752478888113835734503511308860160456935341082139965297319118079703933132969115926951047 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (380978583640758700931569 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1864797929513347043780483335527025726869795964432342566359324408757556784647922835493868340365955596648851885572303758862931278374043886846615425210384384 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (376425193544970789715968 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (601418219624153006304640917576003260733972076072172874726355089905099958132345967014458563676944928373675728888562602849714236475897983038599 : Int) * 380978583640758700931569 * (1864797929513347043780483335527025726869795964432342566359324408757556784647922835493868340365955596648851885572303758862931278374043886846615425210384384 : Int) = (601418219624153006304640917576003260733972076072172874726355089905099958132345967014458563676944928373675728888562602849714236475897983038599 : Int) * 1887355273093161013506880031921232824753970361872996234408383425978752478888113835734503511308860160456935341082139965297319118079703933132969115926951047 * (376425193544970789715968 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogP6) / ((1 : Rat) - (q11EdgeS005G017082P06LogY ^ 2))) = N3.frac (601418219624153006304640917576003260733972076072172874726355089905099958132345967014458563676944928373675728888562602849714236475897983038599) (1864797929513347043780483335527025726869795964432342566359324408757556784647922835493868340365955596648851885572303758862931278374043886846615425210384384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1864797929513347043780483335527025726869795964432342566359324408757556784647922835493868340365955596648851885572303758862931278374043886846615425210384384 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (932398964756673521890241667763512863434897982216171283179662204378778392323961417746934170182977798324425942786151879431465639187021943423307712605192192 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (601418219624153006304640917576003260733972076072172874726355089905099958132345967014458563676944928373675728888562602849714236475897983038599 : Int) * (932398964756673521890241667763512863434897982216171283179662204378778392323961417746934170182977798324425942786151879431465639187021943423307712605192192 : Int) = (601418219624153006304640917576003260733972076072172874726355089905099958132345967014458563676944928373675728888562602849714236475897983038599 : Int) * 1 * 1864797929513347043780483335527025726869795964432342566359324408757556784647922835493868340365955596648851885572303758862931278374043886846615425210384384 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogP6) / ((1 : Rat) - (q11EdgeS005G017082P06LogY ^ 2)))) = N3.frac (601418219624153006304640917576003260733972076072172874726355089905099958132345967014458563676944928373675728888562602849714236475897983038599) (932398964756673521890241667763512863434897982216171283179662204378778392323961417746934170182977798324425942786151879431465639187021943423307712605192192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G017082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G017082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G017082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G017082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1369426876573 : Int) * 274877906944 - (342356719143 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G017082P06LogUp - q11EdgeS005G017082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1369426876572 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (342356719143 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1369426876572 : Int) = (1 : Int) * 1099511627776 * (342356719143 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G017082P06LogUp - q11EdgeS005G017082P06LogDown) / q11EdgeS005G017082P06LogDown) = N3.frac (1) (1369426876572) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (932398964756673521890241667763512863434897982216171283179662204378778392323961417746934170182977798324425942786151879431465639187021943423307712605192192 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((3768276046532110942291403749660223062607270302880892063394877881834104929491960695117344308513829057653028265048306393758856739784296 : Int) * 932398964756673521890241667763512863434897982216171283179662204378778392323961417746934170182977798324425942786151879431465639187021943423307712605192192 - (601418219624153006304640917576003260733972076072172874726355089905099958132345967014458563676944928373675728888562602849714236475897983038599 : Int) * 17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295) * (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) = (236412340023759897805638069485444027617762184758338817379079301480691941326617535288854493126991189784497278698326796730835650714253424309217775029494891243 : Int) * 17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295 * 932398964756673521890241667763512863434897982216171283179662204378778392323961417746934170182977798324425942786151879431465639187021943423307712605192192 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogP6) / ((1 : Rat) - (q11EdgeS005G017082P06LogY ^ 2))))) = N3.frac (236412340023759897805638069485444027617762184758338817379079301480691941326617535288854493126991189784497278698326796730835650714253424309217775029494891243) (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G017082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((236412340023759897805638069485444027617762184758338817379079301480691941326617535288854493126991189784497278698326796730835650714253424309217775029494891243 : Int) * 1 + (0 : Int) * 1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760) * (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) = (236412340023759897805638069485444027617762184758338817379079301480691941326617535288854493126991189784497278698326796730835650714253424309217775029494891243 : Int) * 1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogP6) / ((1 : Rat) - (q11EdgeS005G017082P06LogY ^ 2))))) + ((q11EdgeS005G017082P06LogK : Rat) * L2.lo)) = N3.frac (236412340023759897805638069485444027617762184758338817379079301480691941326617535288854493126991189784497278698326796730835650714253424309217775029494891243) (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (932398964756673521890241667763512863434897982216171283179662204378778392323961417746934170182977798324425942786151879431465639187021943423307712605192192 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((3768276046532110942291403749660223062607270302880892063394877881834104929491960695117344308513829057653028265048306393758856739784296 : Int) * 932398964756673521890241667763512863434897982216171283179662204378778392323961417746934170182977798324425942786151879431465639187021943423307712605192192 + (601418219624153006304640917576003260733972076072172874726355089905099958132345967014458563676944928373675728888562602849714236475897983038599 : Int) * 17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295) * (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) = (236412340025149173892969862930007748137362752290634292874806020821309821584298316192140212310794589066591021482869987664568230326836264195477099370314054933 : Int) * 17165495127763815933160262648045506292184772067595970325953116817282538598710149528934649793312939543755640322457223248250260488885295 * 932398964756673521890241667763512863434897982216171283179662204378778392323961417746934170182977798324425942786151879431465639187021943423307712605192192 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogP6) / ((1 : Rat) - (q11EdgeS005G017082P06LogY ^ 2))))) = N3.frac (236412340025149173892969862930007748137362752290634292874806020821309821584298316192140212310794589066591021482869987664568230326836264195477099370314054933) (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1369426876572 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((236412340025149173892969862930007748137362752290634292874806020821309821584298316192140212310794589066591021482869987664568230326836264195477099370314054933 : Int) * 1369426876572 + (1 : Int) * 1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760) * (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) = (236412340025935576455032720861155343337364094240977714916614436756150942616399608041455601750901726416814938654433247784040152121078458947725028047864053013 : Int) * 1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 * 1369426876572 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogP6) / ((1 : Rat) - (q11EdgeS005G017082P06LogY ^ 2))))) + ((q11EdgeS005G017082P06LogUp - q11EdgeS005G017082P06LogDown) / q11EdgeS005G017082P06LogDown)) = N3.frac (236412340025935576455032720861155343337364094240977714916614436756150942616399608041455601750901726416814938654433247784040152121078458947725028047864053013) (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G017082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((236412340025935576455032720861155343337364094240977714916614436756150942616399608041455601750901726416814938654433247784040152121078458947725028047864053013 : Int) * 1 + (0 : Int) * 1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760) * (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Int) = (236412340025935576455032720861155343337364094240977714916614436756150942616399608041455601750901726416814938654433247784040152121078458947725028047864053013 : Int) * 1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogP6) / ((1 : Rat) - (q11EdgeS005G017082P06LogY ^ 2))))) + ((q11EdgeS005G017082P06LogUp - q11EdgeS005G017082P06LogDown) / q11EdgeS005G017082P06LogDown)) + ((q11EdgeS005G017082P06LogK : Rat) * L2.hi)) = N3.frac (236412340025935576455032720861155343337364094240977714916614436756150942616399608041455601750901726416814938654433247784040152121078458947725028047864053013) (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Nat) := by decide +kernel
  have hInt113 : (241371617828 : Int) * 1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 ≤ (236412340023759897805638069485444027617762184758338817379079301480691941326617535288854493126991189784497278698326796730835650714253424309217775029494891243 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (236412340023759897805638069485444027617762184758338817379079301480691941326617535288854493126991189784497278698326796730835650714253424309217775029494891243 : Int) * 1099511627776 < ((241371617828 : Int)+1) * 1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogP6) / ((1 : Rat) - (q11EdgeS005G017082P06LogY ^ 2))))) + ((q11EdgeS005G017082P06LogK : Rat) * L2.lo))) = N3.frac (241371617828) 1099511627776 := root129_rdn_cert (241371617828 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 : Nat) := by decide +kernel
  have hInt117 : ((241371617831 : Int)-1) * 1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 < (236412340025935576455032720861155343337364094240977714916614436756150942616399608041455601750901726416814938654433247784040152121078458947725028047864053013 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (236412340025935576455032720861155343337364094240977714916614436756150942616399608041455601750901726416814938654433247784040152121078458947725028047864053013 : Int) * 1099511627776 ≤ (241371617831 : Int) * 1076920804293957917783229126266857357267307169459677832072509846057489043134175437497708966561339357064711963918005420743342813261010344653920408058996981760 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogP6) / ((1 : Rat) - (q11EdgeS005G017082P06LogY ^ 2))))) + ((q11EdgeS005G017082P06LogUp - q11EdgeS005G017082P06LogDown) / q11EdgeS005G017082P06LogDown)) + ((q11EdgeS005G017082P06LogK : Rat) * L2.hi))) = N3.frac (241371617831) 1099511627776 := root129_rup_cert (241371617831 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G017082P06LogPositive.lo = N3.frac (60342904457) (274877906944) := by simp only [q11EdgeS005G017082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G017082P06LogPositive.hi = N3.frac (241371617831) (1099511627776) := by simp only [q11EdgeS005G017082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (241371617828 : Int) * 274877906944 = (60342904457 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogP6) / ((1 : Rat) - (q11EdgeS005G017082P06LogY ^ 2))))) + ((q11EdgeS005G017082P06LogK : Rat) * L2.lo))) = q11EdgeS005G017082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (241371617831 : Int) * 1099511627776 = (241371617831 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P06LogY * q11EdgeS005G017082P06LogP6) / ((1 : Rat) - (q11EdgeS005G017082P06LogY ^ 2))))) + ((q11EdgeS005G017082P06LogUp - q11EdgeS005G017082P06LogDown) / q11EdgeS005G017082P06LogDown)) + ((q11EdgeS005G017082P06LogK : Rat) * L2.hi))) = q11EdgeS005G017082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G017082P06LogValue : QI := ⟨((60342904457 : Rat) / 274877906944), ((241371617831 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G017082P06LogValue_exact : logI q11EdgeS005G017082P06LogArgument = q11EdgeS005G017082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082P06LogArgument q11EdgeS005G017082P06LogK q11EdgeS005G017082P06LogPositive q11EdgeS005G017082P06LogValue q11EdgeS005G017082P06LogK_exact q11EdgeS005G017082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P06LogArgument = N3.frac (25696860523577196000223085019748879430843761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20631986582389615662979396202888244025000000 < (25696860523577196000223085019748879430843761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P06LogPositive.lo = N3.frac (60342904457) (274877906944) := by simp only [q11EdgeS005G017082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082P06LogPositive.hi = N3.frac (241371617831) (1099511627776) := by simp only [q11EdgeS005G017082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082P06LogValue.lo = N3.frac (60342904457) (274877906944) := by simp only [q11EdgeS005G017082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082P06LogValue.hi = N3.frac (241371617831) (1099511627776) := by simp only [q11EdgeS005G017082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (60342904457 : Int) * 274877906944 = (60342904457 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082P06LogPositive.lo = q11EdgeS005G017082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (241371617831 : Int) * 1099511627776 = (241371617831 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082P06LogPositive.hi = q11EdgeS005G017082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082P06AtanMagnitude : Rat := ((2028739811868488009319 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082P06AtanReduced : Rat := ((2028739811868488009319 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082P06AtanRatio : Rat := ((-588063971938023981362 : Rat) / 11319827003218488009319)
def q11EdgeS005G017082P06AtanDown : Rat := ((-57119527961 : Rat) / 1099511627776)
def q11EdgeS005G017082P06AtanUp : Rat := ((-7139940995 : Rat) / 137438953472)
def q11EdgeS005G017082P06AtanIndex : Nat := 2
theorem q11EdgeS005G017082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082P06AtanArgument = q11EdgeS005G017082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082P06AtanArgument = N3.frac (-2028739811868488009319) (4645543595675000000000) := by simp only [q11EdgeS005G017082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2028739811868488009319 : Int) * 1 < (0 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G017082P06AtanArgument) = N3.frac (2028739811868488009319) (4645543595675000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2028739811868488009319) (4645543595675000000000))
  have hBridge8 : q11EdgeS005G017082P06AtanMagnitude = N3.frac (2028739811868488009319) (4645543595675000000000) := by simp only [q11EdgeS005G017082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2028739811868488009319 : Int) * 4645543595675000000000 = (2028739811868488009319 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G017082P06AtanArgument) = q11EdgeS005G017082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G017082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082P06AtanMagnitude = q11EdgeS005G017082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G017082P06AtanMagnitude = N3.frac (2028739811868488009319) (4645543595675000000000) := by simp only [q11EdgeS005G017082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2028739811868488009319 : Int) * 1 ≤ (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082P06AtanReduced = N3.frac (2028739811868488009319) (4645543595675000000000) := by simp only [q11EdgeS005G017082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2028739811868488009319 : Int) * 4645543595675000000000 = (2028739811868488009319 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P06AtanMagnitude = q11EdgeS005G017082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082P06AtanIndex_exact : atIdx q11EdgeS005G017082P06AtanReduced = q11EdgeS005G017082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G017082P06AtanReduced = N3.frac (2028739811868488009319) (4645543595675000000000) := by simp only [q11EdgeS005G017082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 4645543595675000000000 ≤ (2028739811868488009319 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 4645543595675000000000 ≤ (2028739811868488009319 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (2028739811868488009319 : Int) * 8 < (5 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G017082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G017082P06AtanIndex]
theorem q11EdgeS005G017082P06AtanRatio_exact : (q11EdgeS005G017082P06AtanReduced - (q11EdgeS005G017082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082P06AtanReduced * ((q11EdgeS005G017082P06AtanIndex : Rat) / 4)) = q11EdgeS005G017082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G017082P06AtanReduced = N3.frac (2028739811868488009319) (4645543595675000000000) := by simp only [q11EdgeS005G017082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G017082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G017082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G017082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2028739811868488009319 : Int) * 2 - (1 : Int) * 4645543595675000000000) * (4645543595675000000000 : Int) = (-294031985969011990681 : Int) * 4645543595675000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082P06AtanReduced - ((q11EdgeS005G017082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-294031985969011990681) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2028739811868488009319 : Int) * (1 : Int) * (9291087191350000000000 : Int) = (2028739811868488009319 : Int) * 4645543595675000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P06AtanReduced * ((q11EdgeS005G017082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (2028739811868488009319) (9291087191350000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9291087191350000000000 + (2028739811868488009319 : Int) * 1) * (9291087191350000000000 : Int) = (11319827003218488009319 : Int) * 1 * 9291087191350000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082P06AtanReduced * ((q11EdgeS005G017082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11319827003218488009319) (9291087191350000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11319827003218488009319 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11319827003218488009319 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-294031985969011990681 : Int) * 9291087191350000000000 * (11319827003218488009319 : Int) = (-588063971938023981362 : Int) * 4645543595675000000000 * (11319827003218488009319 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082P06AtanReduced - ((q11EdgeS005G017082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P06AtanReduced * ((q11EdgeS005G017082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-588063971938023981362) (11319827003218488009319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082P06AtanRatio = N3.frac (-588063971938023981362) (11319827003218488009319) := by simp only [q11EdgeS005G017082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (11319827003218488009319 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11319827003218488009319 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-588063971938023981362 : Int) * 11319827003218488009319 = (-588063971938023981362 : Int) * 11319827003218488009319 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082P06AtanReduced - ((q11EdgeS005G017082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P06AtanReduced * ((q11EdgeS005G017082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082P06AtanDown_exact : rdn q11EdgeS005G017082P06AtanRatio = q11EdgeS005G017082P06AtanDown := by
  have hBridge1 : q11EdgeS005G017082P06AtanRatio = N3.frac (-588063971938023981362) (11319827003218488009319) := by simp only [q11EdgeS005G017082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11319827003218488009319 : Nat) := by decide +kernel
  have hInt3 : (-57119527961 : Int) * 11319827003218488009319 ≤ (-588063971938023981362 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-588063971938023981362 : Int) * 1099511627776 < ((-57119527961 : Int)+1) * 11319827003218488009319 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082P06AtanRatio) = N3.frac (-57119527961) 1099511627776 := root129_rdn_cert (-57119527961 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-57119527961 : Int) * 1099511627776 = (-57119527961 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082P06AtanRatio) = q11EdgeS005G017082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082P06AtanUp_exact : rup q11EdgeS005G017082P06AtanRatio = q11EdgeS005G017082P06AtanUp := by
  have hBridge1 : q11EdgeS005G017082P06AtanRatio = N3.frac (-588063971938023981362) (11319827003218488009319) := by simp only [q11EdgeS005G017082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11319827003218488009319 : Nat) := by decide +kernel
  have hInt3 : ((-57119527960 : Int)-1) * 11319827003218488009319 < (-588063971938023981362 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-588063971938023981362 : Int) * 1099511627776 ≤ (-57119527960 : Int) * 11319827003218488009319 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082P06AtanRatio) = N3.frac (-57119527960) 1099511627776 := root129_rup_cert (-57119527960 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P06AtanUp = N3.frac (-7139940995) (137438953472) := by simp only [q11EdgeS005G017082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-57119527960 : Int) * 137438953472 = (-7139940995 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082P06AtanRatio) = q11EdgeS005G017082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082P06AtanH0 : Rat := ((8939459690077201170885845056966030995555713176077993145927415391378685627040201546851254003253725634969987574882500471003573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G017082P06AtanH1 : Rat := ((2463077852670701077140547016991980913799375364680299091199551192369428286376521144984320070626927227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G017082P06AtanH2 : Rat := ((1222069624014097536054032460120167114468742764121298997249625546338305156693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G017082P06AtanH3 : Rat := ((144385622365750905572151699002626992634391504990815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G017082P06AtanH4 : Rat := ((13268820251490533774410247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G017082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P06AtanP1 : Rat := ((3262640474487460817521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G017082P06AtanP2 : Rat := ((10644822865763763461703903938526241660585441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G017082P06AtanP3 : Rat := ((34730229925590457649228944172743577942442283829519621673330311761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G017082P06AtanP4 : Rat := ((113312253843487061746777871634609314000327091180511932407471034896069038487686861164481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G017082P06AtanP5 : Rat := ((369697145645158232844067900583123434629441069724267105440823513989222552826756636643718732639482334307671601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G017082P06AtanP6 : Rat := ((1206188870684378965462741100404279730893391128140370623741140413902894837862845718446049654562819393342232218966833898165454921121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G017082P06AtanH6_exact : hsum (-q11EdgeS005G017082P06AtanDown ^ 2) 6 0 = q11EdgeS005G017082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge8 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (-3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082P06AtanH5_exact : hsum (-q11EdgeS005G017082P06AtanDown ^ 2) 5 1 = q11EdgeS005G017082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge8 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (-3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3262640474487460817521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH6)) = q11EdgeS005G017082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P06AtanDown ^ 2) 5 0 q11EdgeS005G017082P06AtanH6 q11EdgeS005G017082P06AtanH5 q11EdgeS005G017082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a480df71a0c7a178 : q11EdgeS005G017082P06AtanH4 = N3.frac (13268820251490533774410247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanH4_exact : hsum (-q11EdgeS005G017082P06AtanDown ^ 2) 4 2 = q11EdgeS005G017082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge8 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (-3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P06AtanH4 = N3.frac (13268820251490533774410247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a480df71a0c7a178
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3262640474487460817521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3262640474487460817521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH5) = N3.frac (-3262640474487460817521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3262640474487460817521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268820251490533774410247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH5)) = N3.frac (13268820251490533774410247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268820251490533774410247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268820251490533774410247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH5)) = q11EdgeS005G017082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P06AtanDown ^ 2) 4 1 q11EdgeS005G017082P06AtanH5 q11EdgeS005G017082P06AtanH4 q11EdgeS005G017082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_92cadc714264abd2 : q11EdgeS005G017082P06AtanH3 = N3.frac (144385622365750905572151699002626992634391504990815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanH3_exact : hsum (-q11EdgeS005G017082P06AtanDown ^ 2) 3 3 = q11EdgeS005G017082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge8 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (-3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P06AtanH3 = N3.frac (144385622365750905572151699002626992634391504990815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_92cadc714264abd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P06AtanH4 = N3.frac (13268820251490533774410247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a480df71a0c7a178
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3262640474487460817521 : Int) * (13268820251490533774410247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-43291390001211904287585633755003758792259537687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH4) = N3.frac (-43291390001211904287585633755003758792259537687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-43291390001211904287585633755003758792259537687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144385622365750905572151699002626992634391504990815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH4)) = N3.frac (144385622365750905572151699002626992634391504990815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144385622365750905572151699002626992634391504990815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144385622365750905572151699002626992634391504990815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH4)) = q11EdgeS005G017082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P06AtanDown ^ 2) 3 2 q11EdgeS005G017082P06AtanH4 q11EdgeS005G017082P06AtanH3 q11EdgeS005G017082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_be7027b3955ed6e6 : q11EdgeS005G017082P06AtanH2 = N3.frac (1222069624014097536054032460120167114468742764121298997249625546338305156693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanH2_exact : hsum (-q11EdgeS005G017082P06AtanDown ^ 2) 2 4 = q11EdgeS005G017082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge8 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (-3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P06AtanH2 = N3.frac (1222069624014097536054032460120167114468742764121298997249625546338305156693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be7027b3955ed6e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P06AtanH3 = N3.frac (144385622365750905572151699002626992634391504990815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_92cadc714264abd2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3262640474487460817521 : Int) * (144385622365750905572151699002626992634391504990815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-471078375464560869438541578935083399940715282700988145729510231496069615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH3) = N3.frac (-471078375464560869438541578935083399940715282700988145729510231496069615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-471078375464560869438541578935083399940715282700988145729510231496069615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222069624014097536054032460120167114468742764121298997249625546338305156693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH3)) = N3.frac (1222069624014097536054032460120167114468742764121298997249625546338305156693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222069624014097536054032460120167114468742764121298997249625546338305156693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222069624014097536054032460120167114468742764121298997249625546338305156693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH3)) = q11EdgeS005G017082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P06AtanDown ^ 2) 2 3 q11EdgeS005G017082P06AtanH3 q11EdgeS005G017082P06AtanH2 q11EdgeS005G017082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_50e4b9407c17a998 : q11EdgeS005G017082P06AtanH1 = N3.frac (2463077852670701077140547016991980913799375364680299091199551192369428286376521144984320070626927227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanH1_exact : hsum (-q11EdgeS005G017082P06AtanDown ^ 2) 1 5 = q11EdgeS005G017082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge8 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (-3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P06AtanH1 = N3.frac (2463077852670701077140547016991980913799375364680299091199551192369428286376521144984320070626927227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50e4b9407c17a998
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P06AtanH2 = N3.frac (1222069624014097536054032460120167114468742764121298997249625546338305156693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be7027b3955ed6e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3262640474487460817521 : Int) * (1222069624014097536054032460120167114468742764121298997249625546338305156693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3987173817950068025703053633851778566748358641634858089281864665235496900118690292201139784818053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH2) = N3.frac (-3987173817950068025703053633851778566748358641634858089281864665235496900118690292201139784818053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3987173817950068025703053633851778566748358641634858089281864665235496900118690292201139784818053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463077852670701077140547016991980913799375364680299091199551192369428286376521144984320070626927227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH2)) = N3.frac (2463077852670701077140547016991980913799375364680299091199551192369428286376521144984320070626927227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463077852670701077140547016991980913799375364680299091199551192369428286376521144984320070626927227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463077852670701077140547016991980913799375364680299091199551192369428286376521144984320070626927227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH2)) = q11EdgeS005G017082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P06AtanDown ^ 2) 1 4 q11EdgeS005G017082P06AtanH2 q11EdgeS005G017082P06AtanH1 q11EdgeS005G017082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d86243a09d4caf8 : q11EdgeS005G017082P06AtanH0 = N3.frac (8939459690077201170885845056966030995555713176077993145927415391378685627040201546851254003253725634969987574882500471003573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanH0_exact : hsum (-q11EdgeS005G017082P06AtanDown ^ 2) 0 6 = q11EdgeS005G017082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge8 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (-3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P06AtanH0 = N3.frac (8939459690077201170885845056966030995555713176077993145927415391378685627040201546851254003253725634969987574882500471003573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d86243a09d4caf8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P06AtanH1 = N3.frac (2463077852670701077140547016991980913799375364680299091199551192369428286376521144984320070626927227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50e4b9407c17a998
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3262640474487460817521 : Int) * (2463077852670701077140547016991980913799375364680299091199551192369428286376521144984320070626927227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8036137493937092271914874024405148996717396075266326030819279034658383248153192540467145861951950955416916003069593544267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH1) = N3.frac (-8036137493937092271914874024405148996717396075266326030819279034658383248153192540467145861951950955416916003069593544267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8036137493937092271914874024405148996717396075266326030819279034658383248153192540467145861951950955416916003069593544267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939459690077201170885845056966030995555713176077993145927415391378685627040201546851254003253725634969987574882500471003573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH1)) = N3.frac (8939459690077201170885845056966030995555713176077993145927415391378685627040201546851254003253725634969987574882500471003573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939459690077201170885845056966030995555713176077993145927415391378685627040201546851254003253725634969987574882500471003573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939459690077201170885845056966030995555713176077993145927415391378685627040201546851254003253725634969987574882500471003573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P06AtanDown ^ 2)) * q11EdgeS005G017082P06AtanH1)) = q11EdgeS005G017082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P06AtanDown ^ 2) 0 5 q11EdgeS005G017082P06AtanH1 q11EdgeS005G017082P06AtanH0 q11EdgeS005G017082P06AtanH1_exact hBridge33
theorem q11EdgeS005G017082P06AtanP0_exact : (q11EdgeS005G017082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G017082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_92813a4776ce33fd : q11EdgeS005G017082P06AtanP1 = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanP1_exact : (q11EdgeS005G017082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G017082P06AtanP1 = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92813a4776ce33fd
  have hBridge2 : q11EdgeS005G017082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge10 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3262640474487460817521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P06AtanP0 * (q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3262640474487460817521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3262640474487460817521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P06AtanP0 * (q11EdgeS005G017082P06AtanDown ^ 2)) = q11EdgeS005G017082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P06AtanDown ^ 2) 0 q11EdgeS005G017082P06AtanP0 q11EdgeS005G017082P06AtanP1 q11EdgeS005G017082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e72fca61b113532d : q11EdgeS005G017082P06AtanP2 = N3.frac (10644822865763763461703903938526241660585441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanP2_exact : (q11EdgeS005G017082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G017082P06AtanP2 = N3.frac (10644822865763763461703903938526241660585441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e72fca61b113532d
  have hBridge2 : q11EdgeS005G017082P06AtanP1 = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92813a4776ce33fd
  have hBridge3 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge10 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3262640474487460817521 : Int) * (3262640474487460817521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10644822865763763461703903938526241660585441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P06AtanP1 * (q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (10644822865763763461703903938526241660585441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10644822865763763461703903938526241660585441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10644822865763763461703903938526241660585441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P06AtanP1 * (q11EdgeS005G017082P06AtanDown ^ 2)) = q11EdgeS005G017082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P06AtanDown ^ 2) 1 q11EdgeS005G017082P06AtanP1 q11EdgeS005G017082P06AtanP2 q11EdgeS005G017082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_86033e6b62772d30 : q11EdgeS005G017082P06AtanP3 = N3.frac (34730229925590457649228944172743577942442283829519621673330311761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanP3_exact : (q11EdgeS005G017082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G017082P06AtanP3 = N3.frac (34730229925590457649228944172743577942442283829519621673330311761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86033e6b62772d30
  have hBridge2 : q11EdgeS005G017082P06AtanP2 = N3.frac (10644822865763763461703903938526241660585441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e72fca61b113532d
  have hBridge3 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge10 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10644822865763763461703903938526241660585441 : Int) * (3262640474487460817521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (34730229925590457649228944172743577942442283829519621673330311761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P06AtanP2 * (q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (34730229925590457649228944172743577942442283829519621673330311761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34730229925590457649228944172743577942442283829519621673330311761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (34730229925590457649228944172743577942442283829519621673330311761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P06AtanP2 * (q11EdgeS005G017082P06AtanDown ^ 2)) = q11EdgeS005G017082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P06AtanDown ^ 2) 2 q11EdgeS005G017082P06AtanP2 q11EdgeS005G017082P06AtanP3 q11EdgeS005G017082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1c688072ae2d7c8e : q11EdgeS005G017082P06AtanP4 = N3.frac (113312253843487061746777871634609314000327091180511932407471034896069038487686861164481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanP4_exact : (q11EdgeS005G017082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G017082P06AtanP4 = N3.frac (113312253843487061746777871634609314000327091180511932407471034896069038487686861164481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c688072ae2d7c8e
  have hBridge2 : q11EdgeS005G017082P06AtanP3 = N3.frac (34730229925590457649228944172743577942442283829519621673330311761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86033e6b62772d30
  have hBridge3 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge10 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34730229925590457649228944172743577942442283829519621673330311761 : Int) * (3262640474487460817521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (113312253843487061746777871634609314000327091180511932407471034896069038487686861164481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P06AtanP3 * (q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (113312253843487061746777871634609314000327091180511932407471034896069038487686861164481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113312253843487061746777871634609314000327091180511932407471034896069038487686861164481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (113312253843487061746777871634609314000327091180511932407471034896069038487686861164481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P06AtanP3 * (q11EdgeS005G017082P06AtanDown ^ 2)) = q11EdgeS005G017082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P06AtanDown ^ 2) 3 q11EdgeS005G017082P06AtanP3 q11EdgeS005G017082P06AtanP4 q11EdgeS005G017082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_021174fd393fccec : q11EdgeS005G017082P06AtanP5 = N3.frac (369697145645158232844067900583123434629441069724267105440823513989222552826756636643718732639482334307671601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanP5_exact : (q11EdgeS005G017082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G017082P06AtanP5 = N3.frac (369697145645158232844067900583123434629441069724267105440823513989222552826756636643718732639482334307671601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_021174fd393fccec
  have hBridge2 : q11EdgeS005G017082P06AtanP4 = N3.frac (113312253843487061746777871634609314000327091180511932407471034896069038487686861164481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c688072ae2d7c8e
  have hBridge3 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge10 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113312253843487061746777871634609314000327091180511932407471034896069038487686861164481 : Int) * (3262640474487460817521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (369697145645158232844067900583123434629441069724267105440823513989222552826756636643718732639482334307671601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P06AtanP4 * (q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (369697145645158232844067900583123434629441069724267105440823513989222552826756636643718732639482334307671601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (369697145645158232844067900583123434629441069724267105440823513989222552826756636643718732639482334307671601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (369697145645158232844067900583123434629441069724267105440823513989222552826756636643718732639482334307671601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P06AtanP4 * (q11EdgeS005G017082P06AtanDown ^ 2)) = q11EdgeS005G017082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P06AtanDown ^ 2) 4 q11EdgeS005G017082P06AtanP4 q11EdgeS005G017082P06AtanP5 q11EdgeS005G017082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_95f6b360ba347425 : q11EdgeS005G017082P06AtanP6 = N3.frac (1206188870684378965462741100404279730893391128140370623741140413902894837862845718446049654562819393342232218966833898165454921121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanP6_exact : (q11EdgeS005G017082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G017082P06AtanP6 = N3.frac (1206188870684378965462741100404279730893391128140370623741140413902894837862845718446049654562819393342232218966833898165454921121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_95f6b360ba347425
  have hBridge2 : q11EdgeS005G017082P06AtanP5 = N3.frac (369697145645158232844067900583123434629441069724267105440823513989222552826756636643718732639482334307671601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_021174fd393fccec
  have hBridge3 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57119527961 : Int) * (-57119527961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3262640474487460817521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P06AtanDown ^ 2) = (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanDown) := pow_two q11EdgeS005G017082P06AtanDown
  have hBridge10 : (q11EdgeS005G017082P06AtanDown ^ 2) = N3.frac (3262640474487460817521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (369697145645158232844067900583123434629441069724267105440823513989222552826756636643718732639482334307671601 : Int) * (3262640474487460817521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1206188870684378965462741100404279730893391128140370623741140413902894837862845718446049654562819393342232218966833898165454921121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P06AtanP5 * (q11EdgeS005G017082P06AtanDown ^ 2)) = N3.frac (1206188870684378965462741100404279730893391128140370623741140413902894837862845718446049654562819393342232218966833898165454921121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1206188870684378965462741100404279730893391128140370623741140413902894837862845718446049654562819393342232218966833898165454921121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1206188870684378965462741100404279730893391128140370623741140413902894837862845718446049654562819393342232218966833898165454921121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P06AtanP5 * (q11EdgeS005G017082P06AtanDown ^ 2)) = q11EdgeS005G017082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P06AtanDown ^ 2) 5 q11EdgeS005G017082P06AtanP5 q11EdgeS005G017082P06AtanP6 q11EdgeS005G017082P06AtanP5_exact hBridge19
def q11EdgeS005G017082P06AtanSeries : QI := ⟨((-8024886257813762847336039111775136018721830055878164717045278442045132629107943329582349584088220421625384431972323725521538892895748279852356254851630730313729 : Rat) / (45045 * 2 ^ 520)), ((-8024886257673143206431268489360007132477592313089799178392807142866671838364011994789355468794715173401601109529629088206670150689599216910882943235866766868479 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G017082P06AtanShifted : QI := ⟨((6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G017082P06AtanPositive : QI := ⟨((6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G017082P06AtanValue : QI := ⟨((-452717710875 : Rat) / 1099511627776), ((-452717710873 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_be9ab6692befdd4b : q11EdgeS005G017082P06AtanSeries.lo = N3.frac (-8024886257813762847336039111775136018721830055878164717045278442045132629107943329582349584088220421625384431972323725521538892895748279852356254851630730313729) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13fa7384d50e0955 : q11EdgeS005G017082P06AtanSeries.hi = N3.frac (-8024886257673143206431268489360007132477592313089799178392807142866671838364011994789355468794715173401601109529629088206670150689599216910882943235866766868479) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanSeries_exact : atser q11EdgeS005G017082P06AtanRatio = q11EdgeS005G017082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082P06AtanRatio q11EdgeS005G017082P06AtanDown q11EdgeS005G017082P06AtanUp q11EdgeS005G017082P06AtanH0 q11EdgeS005G017082P06AtanP6 q11EdgeS005G017082P06AtanSeries
    q11EdgeS005G017082P06AtanDown_exact q11EdgeS005G017082P06AtanUp_exact q11EdgeS005G017082P06AtanH0_exact q11EdgeS005G017082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P06AtanDown = N3.frac (-57119527961) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P06AtanUp = N3.frac (-7139940995) (137438953472) := by simp only [q11EdgeS005G017082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P06AtanH0 = N3.frac (8939459690077201170885845056966030995555713176077993145927415391378685627040201546851254003253725634969987574882500471003573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d86243a09d4caf8
  have hBridge7 : q11EdgeS005G017082P06AtanP6 = N3.frac (1206188870684378965462741100404279730893391128140370623741140413902894837862845718446049654562819393342232218966833898165454921121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_95f6b360ba347425
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-57119527961 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-57119527961 : Int) * (8939459690077201170885845056966030995555713176077993145927415391378685627040201546851254003253725634969987574882500471003573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-510617717723597086529035965870484845277837225494283045815567356724316592013151609926445654546764366384090684679323566943084257704404653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanH0) = N3.frac (-510617717723597086529035965870484845277837225494283045815567356724316592013151609926445654546764366384090684679323566943084257704404653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G017082P06AtanDown) = N3.frac (57119527961) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57119527961) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57119527961 : Int) * (1206188870684378965462741100404279730893391128140370623741140413902894837862845718446049654562819393342232218966833898165454921121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (68896938925303397523669293588246164492830610053923233775685080297953514830149377497808266713795353569004690473431143377904328971256008964281 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G017082P06AtanDown) * q11EdgeS005G017082P06AtanP6) = N3.frac (68896938925303397523669293588246164492830610053923233775685080297953514830149377497808266713795353569004690473431143377904328971256008964281) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68896938925303397523669293588246164492830610053923233775685080297953514830149377497808266713795353569004690473431143377904328971256008964281 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (68896938925303397523669293588246164492830610053923233775685080297953514830149377497808266713795353569004690473431143377904328971256008964281 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G017082P06AtanDown) * q11EdgeS005G017082P06AtanP6) / (13 : Rat)) = N3.frac (68896938925303397523669293588246164492830610053923233775685080297953514830149377497808266713795353569004690473431143377904328971256008964281) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-510617717723597086529035965870484845277837225494283045815567356724316592013151609926445654546764366384090684679323566943084257704404653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (68896938925303397523669293588246164492830610053923233775685080297953514830149377497808266713795353569004690473431143377904328971256008964281 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8024886257813762847336039111775136018721830055878164717045278442045132629107943329582349584088220421625384431972323725521538892895748279852356254851630730313729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanH0) - (((-q11EdgeS005G017082P06AtanDown) * q11EdgeS005G017082P06AtanP6) / (13 : Rat))) = N3.frac (-8024886257813762847336039111775136018721830055878164717045278442045132629107943329582349584088220421625384431972323725521538892895748279852356254851630730313729) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-510617717723597086529035965870484845277837225494283045815567356724316592013151609926445654546764366384090684679323566943084257704404653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (68896938925303397523669293588246164492830610053923233775685080297953514830149377497808266713795353569004690473431143377904328971256008964281 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8024886257813762369880252359422591179693625489332244781729150768357122563610336864764491811153034361814096105370523492319033912017924670975356484047488607846399 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanH0) + (((-q11EdgeS005G017082P06AtanDown) * q11EdgeS005G017082P06AtanP6) / (13 : Rat))) = N3.frac (-8024886257813762369880252359422591179693625489332244781729150768357122563610336864764491811153034361814096105370523492319033912017924670975356484047488607846399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-7139940995 : Int) * 1099511627776 - (-57119527961 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G017082P06AtanUp - q11EdgeS005G017082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-8024886257813762369880252359422591179693625489332244781729150768357122563610336864764491811153034361814096105370523492319033912017924670975356484047488607846399 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8024886257673143206431268489360007132477592313089799178392807142866671838364011994789355468794715173401601109529629088206670150689599216910882943235866766868479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanH0) + (((-q11EdgeS005G017082P06AtanDown) * q11EdgeS005G017082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P06AtanUp - q11EdgeS005G017082P06AtanDown)) = N3.frac (-8024886257673143206431268489360007132477592313089799178392807142866671838364011994789355468794715173401601109529629088206670150689599216910882943235866766868479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G017082P06AtanSeries.lo = N3.frac (-8024886257813762847336039111775136018721830055878164717045278442045132629107943329582349584088220421625384431972323725521538892895748279852356254851630730313729) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be9ab6692befdd4b
  have hBridge53 : q11EdgeS005G017082P06AtanSeries.hi = N3.frac (-8024886257673143206431268489360007132477592313089799178392807142866671838364011994789355468794715173401601109529629088206670150689599216910882943235866766868479) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13fa7384d50e0955
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-8024886257813762847336039111775136018721830055878164717045278442045132629107943329582349584088220421625384431972323725521538892895748279852356254851630730313729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8024886257813762847336039111775136018721830055878164717045278442045132629107943329582349584088220421625384431972323725521538892895748279852356254851630730313729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanH0) - (((-q11EdgeS005G017082P06AtanDown) * q11EdgeS005G017082P06AtanP6) / (13 : Rat))) = q11EdgeS005G017082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-8024886257673143206431268489360007132477592313089799178392807142866671838364011994789355468794715173401601109529629088206670150689599216910882943235866766868479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8024886257673143206431268489360007132477592313089799178392807142866671838364011994789355468794715173401601109529629088206670150689599216910882943235866766868479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G017082P06AtanDown * q11EdgeS005G017082P06AtanH0) + (((-q11EdgeS005G017082P06AtanDown) * q11EdgeS005G017082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P06AtanUp - q11EdgeS005G017082P06AtanDown)) = q11EdgeS005G017082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_82fa0d48589fbb41 : q11EdgeS005G017082P06AtanShifted.lo = N3.frac (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0d36761ce49a9dc : q11EdgeS005G017082P06AtanShifted.hi = N3.frac (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanShifted_exact : atanS q11EdgeS005G017082P06AtanReduced = q11EdgeS005G017082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082P06AtanReduced q11EdgeS005G017082P06AtanRatio q11EdgeS005G017082P06AtanIndex q11EdgeS005G017082P06AtanSeries q11EdgeS005G017082P06AtanShifted
    q11EdgeS005G017082P06AtanIndex_exact q11EdgeS005G017082P06AtanRatio_exact q11EdgeS005G017082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P06AtanSeries.lo = N3.frac (-8024886257813762847336039111775136018721830055878164717045278442045132629107943329582349584088220421625384431972323725521538892895748279852356254851630730313729) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be9ab6692befdd4b
  have hBridge9 : q11EdgeS005G017082P06AtanSeries.hi = N3.frac (-8024886257673143206431268489360007132477592313089799178392807142866671838364011994789355468794715173401601109529629088206670150689599216910882943235866766868479) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13fa7384d50e0955
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8024886257813762847336039111775136018721830055878164717045278442045132629107943329582349584088220421625384431972323725521538892895748279852356254851630730313729 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G017082P06AtanSeries.lo) = N3.frac (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8024886257673143206431268489360007132477592313089799178392807142866671838364011994789355468794715173401601109529629088206670150689599216910882943235866766868479 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G017082P06AtanSeries.hi) = N3.frac (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082P06AtanShifted.lo = N3.frac (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82fa0d48589fbb41
  have hBridge21 : q11EdgeS005G017082P06AtanShifted.hi = N3.frac (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0d36761ce49a9dc
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G017082P06AtanSeries.lo) = q11EdgeS005G017082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G017082P06AtanSeries.hi) = q11EdgeS005G017082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9962a7035e5567f1 : q11EdgeS005G017082P06AtanPositive.lo = N3.frac (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bd5389c44ea61f5 : q11EdgeS005G017082P06AtanPositive.hi = N3.frac (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P06AtanPositive_exact : atanP q11EdgeS005G017082P06AtanMagnitude = q11EdgeS005G017082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082P06AtanMagnitude q11EdgeS005G017082P06AtanReduced q11EdgeS005G017082P06AtanShifted q11EdgeS005G017082P06AtanPositive
    q11EdgeS005G017082P06AtanReduced_exact q11EdgeS005G017082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P06AtanMagnitude = N3.frac (2028739811868488009319) (4645543595675000000000) := by simp only [q11EdgeS005G017082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2028739811868488009319 : Int) * 1 ≤ (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P06AtanShifted.lo = N3.frac (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82fa0d48589fbb41
  have hBridge10 : q11EdgeS005G017082P06AtanShifted.hi = N3.frac (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0d36761ce49a9dc
  have hBridge11 : q11EdgeS005G017082P06AtanPositive.lo = N3.frac (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9962a7035e5567f1
  have hBridge12 : q11EdgeS005G017082P06AtanPositive.hi = N3.frac (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bd5389c44ea61f5
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G017082P06AtanShifted.lo = q11EdgeS005G017082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G017082P06AtanShifted.hi = q11EdgeS005G017082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G017082P06AtanValue_exact : atanI q11EdgeS005G017082P06AtanArgument = q11EdgeS005G017082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082P06AtanArgument q11EdgeS005G017082P06AtanMagnitude q11EdgeS005G017082P06AtanPositive q11EdgeS005G017082P06AtanValue
    q11EdgeS005G017082P06AtanMagnitude_exact q11EdgeS005G017082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P06AtanArgument = N3.frac (-2028739811868488009319) (4645543595675000000000) := by simp only [q11EdgeS005G017082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2028739811868488009319 : Int) * 1 < (0 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P06AtanPositive.lo = N3.frac (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9962a7035e5567f1
  have hBridge10 : q11EdgeS005G017082P06AtanPositive.hi = N3.frac (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bd5389c44ea61f5
  have hBridge11 : (-q11EdgeS005G017082P06AtanPositive.hi) = N3.frac (-1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-452717710875 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2323670139334971425681984047281995392553790397343310704092769864679066291312052147164759019698365887489388665411002112028466453283769301290524215025628674553968423736593874944 rfl
  have hInt14 : (-1214233127244389462908693277640664558238230015228688982305607130726026003036245300967368784960748664100118497735127000277281210687524794044008903250301081181435319127054782781 : Int) * 1099511627776 < ((-452717710875 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 625327459318662785012898550589988683678182421936886364752727328838740645868919159329579006478041167687845148319516755943737373138418849311219455479640163846031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G017082P06AtanPositive.hi)) = N3.frac (-452717710875) 1099511627776 := root129_rdn_cert (-452717710875 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G017082P06AtanPositive.lo) = N3.frac (-6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-452717710873 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11618400777755047841907988434389896686111610422743783212484520346359033883309281852860134573241671289371852552935451836595765014265730981082613354317756666075607823151332851711 rfl
  have hInt19 : (-6071165636208536780537406452851434082737979528320904989062861726730607387653320264559315113192417202350099470339387342892472862292731879368583640588655256604167686547884288463 : Int) * 1099511627776 ≤ (-452717710873 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3126587215513123211566424554970023695048253673657202131742965621230000802595574679611555557640363986514316515717142503265254117845209771926104998208587525924392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G017082P06AtanPositive.lo)) = N3.frac (-452717710873) 1099511627776 := root129_rup_cert (-452717710873 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G017082P06AtanValue.lo = N3.frac (-452717710875) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G017082P06AtanValue.hi = N3.frac (-452717710873) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-452717710875 : Int) * 1099511627776 = (-452717710875 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G017082P06AtanPositive.hi)) = q11EdgeS005G017082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-452717710873 : Int) * 1099511627776 = (-452717710873 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G017082P06AtanPositive.lo)) = q11EdgeS005G017082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G017082P06 : EV := ⟨⟨((-25832372207 : Rat) / 1099511627776), ((-25832372203 : Rat) / 1099511627776)⟩, ⟨((60342904457 : Rat) / 549755813888), ((241371617831 : Rat) / 2199023255552)⟩, ⟨((-452717710875 : Rat) / 1099511627776), ((-452717710873 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G017082P06AtU_exact : edge q11EdgeS005G017082P06U q11EdgeS005G017082Y = q11EdgeS005G017082P06 := by
  refine q11Edge082_exact q11EdgeS005G017082P06U q11EdgeS005G017082Y q11EdgeS005G017082P06LogArgument q11EdgeS005G017082P06AtanArgument q11EdgeS005G017082P06LogValue q11EdgeS005G017082P06AtanValue q11EdgeS005G017082P06
    q11EdgeS005G017082P06LogArgument_exact q11EdgeS005G017082P06AtanArgument_exact q11EdgeS005G017082P06LogValue_exact q11EdgeS005G017082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P06U = N3.frac (-2028739811868488009319) (4542244663422437845000) := by simp only [q11EdgeS005G017082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-2028739811868488009319 : Int) * 1 < (0 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G017082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082P06LogValue.lo = N3.frac (60342904457) (274877906944) := by simp only [q11EdgeS005G017082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082P06LogValue.hi = N3.frac (241371617831) (1099511627776) := by simp only [q11EdgeS005G017082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (60342904457 : Int) * (549755813888 : Int) = (60342904457 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.lo) = N3.frac (60342904457) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (241371617831 : Int) * (2199023255552 : Int) = (241371617831 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.hi) = N3.frac (241371617831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082P06AtanValue.lo = N3.frac (-452717710875) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082P06AtanValue.hi = N3.frac (-452717710873) (1099511627776) := by simp only [q11EdgeS005G017082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((241371617831 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1957651637721 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1957651637721) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2028739811868488009319 : Int) * (-1957651637721 : Int) * (9988501647272907764156271165440000 : Int) = (3971565815214138984515391459921999 : Int) * 4542244663422437845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.hi) - (1 : Rat))) = N3.frac (3971565815214138984515391459921999) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (-452717710875 : Int) * (15607033823863918381494173696 : Int) = (-6572249570012507970205078125 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082P06AtanValue.lo) = N3.frac (-6572249570012507970205078125) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3971565815214138984515391459921999 : Int) * 15607033823863918381494173696 + (-6572249570012507970205078125 : Int) * 9988501647272907764156271165440000) * (9988501647272907764156271165440000 : Int) = (-234673909593866116415858540078001 : Int) * 9988501647272907764156271165440000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P06AtanValue.lo)) = N3.frac (-234673909593866116415858540078001) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((60342904457 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-489412909431 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.lo) - (1 : Rat)) = N3.frac (-489412909431) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2497125411818226941039067791360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2028739811868488009319 : Int) * (-489412909431 : Int) * (2497125411818226941039067791360000 : Int) = (992891453805056300987749230987489 : Int) * 4542244663422437845000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.lo) - (1 : Rat))) = N3.frac (992891453805056300987749230987489) (2497125411818226941039067791360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (-452717710873 : Int) * (15607033823863918381494173696 : Int) = (-6572249569983473322732109375 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082P06AtanValue.hi) = N3.frac (-6572249569983473322732109375) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2497125411818226941039067791360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2497125411818226941039067791360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((992891453805056300987749230987489 : Int) * 15607033823863918381494173696 + (-6572249569983473322732109375 : Int) * 2497125411818226941039067791360000) * (2497125411818226941039067791360000 : Int) = (-58668477392299430649388269012511 : Int) * 2497125411818226941039067791360000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P06AtanValue.hi)) = N3.frac (-58668477392299430649388269012511) (2497125411818226941039067791360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9988501647272907764156271165440000 : Nat) := by decide +kernel
  have hInt79 : (-25832372207 : Int) * 9988501647272907764156271165440000 ≤ (-234673909593866116415858540078001 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-234673909593866116415858540078001 : Int) * 1099511627776 < ((-25832372207 : Int)+1) * 9988501647272907764156271165440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P06AtanValue.lo))) = N3.frac (-25832372207) 1099511627776 := root129_rdn_cert (-25832372207 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2497125411818226941039067791360000 : Nat) := by decide +kernel
  have hInt83 : ((-25832372203 : Int)-1) * 2497125411818226941039067791360000 < (-58668477392299430649388269012511 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-58668477392299430649388269012511 : Int) * 1099511627776 ≤ (-25832372203 : Int) * 2497125411818226941039067791360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P06AtanValue.hi))) = N3.frac (-25832372203) 1099511627776 := root129_rup_cert (-25832372203 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082P06.g.lo = N3.frac (-25832372207) (1099511627776) := by simp only [q11EdgeS005G017082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-25832372207 : Int) * 1099511627776 = (-25832372207 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P06AtanValue.lo))) = q11EdgeS005G017082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082P06.g.hi = N3.frac (-25832372203) (1099511627776) := by simp only [q11EdgeS005G017082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-25832372203 : Int) * 1099511627776 = (-25832372203 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P06AtanValue.hi))) = q11EdgeS005G017082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082P06.l.lo = N3.frac (60342904457) (549755813888) := by simp only [q11EdgeS005G017082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (60342904457 : Int) * 549755813888 = (60342904457 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.lo) = q11EdgeS005G017082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082P06.l.hi = N3.frac (241371617831) (2199023255552) := by simp only [q11EdgeS005G017082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (241371617831 : Int) * 2199023255552 = (241371617831 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P06LogValue.hi) = q11EdgeS005G017082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082P06.a.lo = N3.frac (-452717710875) (1099511627776) := by simp only [q11EdgeS005G017082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-452717710875 : Int) * 1099511627776 = (-452717710875 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082P06AtanValue.lo = q11EdgeS005G017082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082P06.a.hi = N3.frac (-452717710873) (1099511627776) := by simp only [q11EdgeS005G017082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-452717710873 : Int) * 1099511627776 = (-452717710873 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082P06AtanValue.hi = q11EdgeS005G017082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082P06_exact : edge (q11EdgeS005G017082X - pinnedEdge 6) q11EdgeS005G017082Y = q11EdgeS005G017082P06 := by
  rw [q11EdgeS005G017082P06U_exact]
  exact q11EdgeS005G017082P06AtU_exact

end Li2Lean.P0.Q11Data
end
