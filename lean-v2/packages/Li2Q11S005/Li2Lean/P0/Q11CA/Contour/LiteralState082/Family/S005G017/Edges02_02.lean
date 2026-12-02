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

def q11EdgeS005G017082P02U : Rat := ((242382519842730913181 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082P02LogArgument : Rat := ((21639824585242319723567782557908882159538761 : Rat) / 20631986582389615662979396202888244025000000)
def q11EdgeS005G017082P02AtanArgument : Rat := ((242382519842730913181 : Rat) / 4645543595675000000000)
theorem q11EdgeS005G017082P02U_exact : q11EdgeS005G017082X - pinnedEdge 2 = q11EdgeS005G017082P02U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 32 - (16 : Int) * 4542244663422437845000) * (4542244663422437845000 : Int) = (242382519842730913181 : Int) * 4542244663422437845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X - pinnedEdge 2) = N3.frac (242382519842730913181) (4542244663422437845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082P02U = N3.frac (242382519842730913181) (4542244663422437845000) := by simp only [q11EdgeS005G017082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (242382519842730913181 : Int) * 4542244663422437845000 = (242382519842730913181 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X - pinnedEdge 2) = q11EdgeS005G017082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082P02LogArgument_exact : q11EdgeS005G017082P02U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082P02LogArgument := by
  have hBridge1 : q11EdgeS005G017082P02U = N3.frac (242382519842730913181) (4542244663422437845000) := by simp only [q11EdgeS005G017082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242382519842730913181 : Int) * (242382519842730913181 : Int) * (20631986582389615662979396202888244025000000 : Int) = (58749285925311844862157557908882159538761 : Int) * 4542244663422437845000 * 4542244663422437845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P02U * q11EdgeS005G017082P02U) = N3.frac (58749285925311844862157557908882159538761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02U ^ 2) = (q11EdgeS005G017082P02U * q11EdgeS005G017082P02U) := pow_two q11EdgeS005G017082P02U
  have hBridge8 : (q11EdgeS005G017082P02U ^ 2) = N3.frac (58749285925311844862157557908882159538761) (20631986582389615662979396202888244025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((58749285925311844862157557908882159538761 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 20631986582389615662979396202888244025000000) * (20631986582389615662979396202888244025000000 : Int) = (21639824585242319723567782557908882159538761 : Int) * 20631986582389615662979396202888244025000000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082P02U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (21639824585242319723567782557908882159538761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082P02LogArgument = N3.frac (21639824585242319723567782557908882159538761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21639824585242319723567782557908882159538761 : Int) * 20631986582389615662979396202888244025000000 = (21639824585242319723567782557908882159538761 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082P02U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082P02AtanArgument_exact : q11EdgeS005G017082P02U / q11EdgeS005G017082Y = q11EdgeS005G017082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G017082P02U = N3.frac (242382519842730913181) (4542244663422437845000) := by simp only [q11EdgeS005G017082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (242382519842730913181 : Int) * 908448932684487569 * (4645543595675000000000 : Int) = (242382519842730913181 : Int) * 4542244663422437845000 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P02U / q11EdgeS005G017082Y) = N3.frac (242382519842730913181) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082P02AtanArgument = N3.frac (242382519842730913181) (4645543595675000000000) := by simp only [q11EdgeS005G017082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (242382519842730913181 : Int) * 4645543595675000000000 = (242382519842730913181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P02U / q11EdgeS005G017082Y) = q11EdgeS005G017082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082P02LogK : Int := 0
def q11EdgeS005G017082P02LogDown : Rat := ((576610465005 : Rat) / 549755813888)
def q11EdgeS005G017082P02LogUp : Rat := ((1153220930011 : Rat) / 1099511627776)
def q11EdgeS005G017082P02LogY : Rat := ((26854651117 : Rat) / 1126366278893)
theorem q11EdgeS005G017082P02LogK_exact : logRed q11EdgeS005G017082P02LogArgument = q11EdgeS005G017082P02LogK := by
  have hBridge1 : q11EdgeS005G017082P02LogArgument = N3.frac (21639824585242319723567782557908882159538761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20631986582389615662979396202888244025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-2381531628144178754945683236800991145417159 : Int) * 21639824585242319723567782557908882159538761 + (2497865461062045291517391072121607632563295 : Int) * 20631986582389615662979396202888244025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082P02LogArgument.num = (21639824585242319723567782557908882159538761 : Int) ∧ q11EdgeS005G017082P02LogArgument.den = (20631986582389615662979396202888244025000000 : Nat) := N3.canonical hInt2 (-2381531628144178754945683236800991145417159) (2497865461062045291517391072121607632563295) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 21639824585242319723567782557908882159538761 := by decide +kernel
  have hInt6 : (21639824585242319723567782557908882159538761 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 21639824585242319723567782557908882159538761 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 20631986582389615662979396202888244025000000 := by decide +kernel
  have hInt9 : (20631986582389615662979396202888244025000000 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 20631986582389615662979396202888244025000000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21639824585242319723567782557908882159538761 : Int) * 1 * (20631986582389615662979396202888244025000000 : Int) = (21639824585242319723567782557908882159538761 : Int) * 20631986582389615662979396202888244025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P02LogArgument / pow2z (0 : Int)) = N3.frac (21639824585242319723567782557908882159538761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (21639824585242319723567782557908882159538761 : Int) * 3 ≤ (4 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082P02LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 20631986582389615662979396202888244025000000 ≤ (21639824585242319723567782557908882159538761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G017082P02LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 143 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082P02LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 21639824585242319723567782557908882159538761 : Int) - (Nat.log2 20631986582389615662979396202888244025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G017082P02LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G017082P02LogDown_exact : rdn (q11EdgeS005G017082P02LogArgument / pow2z q11EdgeS005G017082P02LogK) = q11EdgeS005G017082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P02LogArgument = N3.frac (21639824585242319723567782557908882159538761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21639824585242319723567782557908882159538761 : Int) * 1 * (20631986582389615662979396202888244025000000 : Int) = (21639824585242319723567782557908882159538761 : Int) * 20631986582389615662979396202888244025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P02LogArgument / pow2z q11EdgeS005G017082P02LogK) = N3.frac (21639824585242319723567782557908882159538761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20631986582389615662979396202888244025000000 : Nat) := by decide +kernel
  have hInt17 : (1153220930010 : Int) * 20631986582389615662979396202888244025000000 ≤ (21639824585242319723567782557908882159538761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (21639824585242319723567782557908882159538761 : Int) * 1099511627776 < ((1153220930010 : Int)+1) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082P02LogArgument / pow2z q11EdgeS005G017082P02LogK)) = N3.frac (1153220930010) 1099511627776 := root129_rdn_cert (1153220930010 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P02LogDown = N3.frac (576610465005) (549755813888) := by simp only [q11EdgeS005G017082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1153220930010 : Int) * 549755813888 = (576610465005 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082P02LogArgument / pow2z q11EdgeS005G017082P02LogK)) = q11EdgeS005G017082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P02LogUp_exact : rup (q11EdgeS005G017082P02LogArgument / pow2z q11EdgeS005G017082P02LogK) = q11EdgeS005G017082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P02LogArgument = N3.frac (21639824585242319723567782557908882159538761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21639824585242319723567782557908882159538761 : Int) * 1 * (20631986582389615662979396202888244025000000 : Int) = (21639824585242319723567782557908882159538761 : Int) * 20631986582389615662979396202888244025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P02LogArgument / pow2z q11EdgeS005G017082P02LogK) = N3.frac (21639824585242319723567782557908882159538761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20631986582389615662979396202888244025000000 : Nat) := by decide +kernel
  have hInt17 : ((1153220930011 : Int)-1) * 20631986582389615662979396202888244025000000 < (21639824585242319723567782557908882159538761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (21639824585242319723567782557908882159538761 : Int) * 1099511627776 ≤ (1153220930011 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082P02LogArgument / pow2z q11EdgeS005G017082P02LogK)) = N3.frac (1153220930011) 1099511627776 := root129_rup_cert (1153220930011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P02LogUp = N3.frac (1153220930011) (1099511627776) := by simp only [q11EdgeS005G017082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1153220930011 : Int) * 1099511627776 = (1153220930011 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082P02LogArgument / pow2z q11EdgeS005G017082P02LogK)) = q11EdgeS005G017082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P02LogY_exact : logCoordinate q11EdgeS005G017082P02LogDown = q11EdgeS005G017082P02LogY := by
  have hBridge1 : q11EdgeS005G017082P02LogDown = N3.frac (576610465005) (549755813888) := by simp only [q11EdgeS005G017082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((576610465005 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (26854651117 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082P02LogDown - (1 : Rat)) = N3.frac (26854651117) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((576610465005 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1126366278893 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P02LogDown + (1 : Rat)) = N3.frac (1126366278893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26854651117 : Int) * 549755813888 * (1126366278893 : Int) = (26854651117 : Int) * 549755813888 * (1126366278893 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082P02LogDown - (1 : Rat)) / (q11EdgeS005G017082P02LogDown + (1 : Rat))) = N3.frac (26854651117) (1126366278893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082P02LogDown = ((q11EdgeS005G017082P02LogDown - (1 : Rat)) / (q11EdgeS005G017082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082P02LogDown = N3.frac (26854651117) (1126366278893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26854651117 : Int) * 1126366278893 = (26854651117 : Int) * 1126366278893 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082P02LogDown = q11EdgeS005G017082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082P02LogH0 : Rat := ((1627361020944423008985028350220417296295227886733300889673479492779888871850329657271580260342972761380879539433066197893076 : Rat) / 1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255)
def q11EdgeS005G017082P02LogH1 : Rat := ((427631039135405506261686728496309267352990919697710014440671503356645561563338768240098226579119589 : Rat) / 1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495)
def q11EdgeS005G017082P02LogH2 : Rat := ((202250410322186082913369791517295835283825646780843438839244468656082835616 : Rat) / 1010841444177071480758391710044426515560773027626010781191876394659709755255)
def q11EdgeS005G017082P02LogH3 : Rat := ((159421103131979823837166506394211527441983806250719 : Rat) / 1115454333438000021601845929737313084830245768479493)
def q11EdgeS005G017082P02LogH4 : Rat := ((13962201487079440134489140 : Rat) / 125601398428499082273239451)
def q11EdgeS005G017082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P02LogP1 : Rat := ((721172286615789347689 : Rat) / 1268700994227263457305449)
def q11EdgeS005G017082P02LogP2 : Rat := ((520089466982646219513846414835244129640721 : Rat) / 1609602212753246784418248094859037640447685091601)
def q11EdgeS005G017082P02LogP3 : Rat := ((375074110148662050069221846237130708835805397256732134521643769 : Rat) / 2042103927630447435875538808170558617294490964901031881195709888201433849)
def q11EdgeS005G017082P02LogP4 : Rat := ((270493053666293052113343915720207629362109155395806436526301944548273548564541399841 : Rat) / 2590819283300148325330379251536216349420034728298333222131346182622593606292635664521795760743201)
def q11EdgeS005G017082P02LogP5 : Rat := ((195072094026207982610069631251722405215576630098857242617585452630762729896455958106666217449524318317449 : Rat) / 3286975000586064328270504771113063371157281483578218072588396823574906261054873031866702745529080114968756741829107002249)
def q11EdgeS005G017082P02LogP6 : Rat := ((140680588103810672263078049870681122278102629601975348116748869689888028598740877023576220832468043779281978278458313736525361 : Rat) / 4170188451243699698534500936214036493796279879974471919778358243889725339124646420775485903206320939617478485179658528062897674094973419522954801)
theorem q11EdgeS005G017082P02LogH6_exact : hsum (q11EdgeS005G017082P02LogY ^ 2) 6 0 = q11EdgeS005G017082P02LogH6 := by
  have hBridge1 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge8 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082P02LogH5_exact : hsum (q11EdgeS005G017082P02LogY ^ 2) 5 1 = q11EdgeS005G017082P02LogH5 := by
  have hBridge1 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge8 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (721172286615789347689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1268700994227263457305449 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH6)) = q11EdgeS005G017082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P02LogY ^ 2) 5 0 q11EdgeS005G017082P02LogH6 q11EdgeS005G017082P02LogH5 q11EdgeS005G017082P02LogH6_exact hBridge32
theorem q11EdgeS005G017082P02LogH4_exact : hsum (q11EdgeS005G017082P02LogY ^ 2) 4 2 = q11EdgeS005G017082P02LogH4 := by
  have hBridge1 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge8 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P02LogH4 = N3.frac (13962201487079440134489140) (125601398428499082273239451) := by simp only [q11EdgeS005G017082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13955710936499898030359939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (721172286615789347689 : Int) * (1 : Int) * (13955710936499898030359939 : Int) = (721172286615789347689 : Int) * 1268700994227263457305449 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH5) = N3.frac (721172286615789347689) (13955710936499898030359939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13955710936499898030359939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (125601398428499082273239451 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13955710936499898030359939 + (721172286615789347689 : Int) * 9) * (125601398428499082273239451 : Int) = (13962201487079440134489140 : Int) * 9 * 13955710936499898030359939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH5)) = N3.frac (13962201487079440134489140) (125601398428499082273239451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125601398428499082273239451 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (125601398428499082273239451 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13962201487079440134489140 : Int) * 125601398428499082273239451 = (13962201487079440134489140 : Int) * 125601398428499082273239451 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH5)) = q11EdgeS005G017082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P02LogY ^ 2) 4 1 q11EdgeS005G017082P02LogH5 q11EdgeS005G017082P02LogH4 q11EdgeS005G017082P02LogH5_exact hBridge32
theorem q11EdgeS005G017082P02LogH3_exact : hsum (q11EdgeS005G017082P02LogY ^ 2) 3 3 = q11EdgeS005G017082P02LogH3 := by
  have hBridge1 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge8 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P02LogH3 = N3.frac (159421103131979823837166506394211527441983806250719) (1115454333438000021601845929737313084830245768479493) := by simp only [q11EdgeS005G017082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P02LogH4 = N3.frac (13962201487079440134489140) (125601398428499082273239451) := by simp only [q11EdgeS005G017082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (125601398428499082273239451 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (159350619062571431657406561391044726404320824068499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (721172286615789347689 : Int) * (13962201487079440134489140 : Int) * (159350619062571431657406561391044726404320824068499 : Int) = (10069152772627454251420714738114433951854597460 : Int) * 1268700994227263457305449 * 125601398428499082273239451 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH4) = N3.frac (10069152772627454251420714738114433951854597460) (159350619062571431657406561391044726404320824068499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (159350619062571431657406561391044726404320824068499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1115454333438000021601845929737313084830245768479493 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 159350619062571431657406561391044726404320824068499 + (10069152772627454251420714738114433951854597460 : Int) * 7) * (1115454333438000021601845929737313084830245768479493 : Int) = (159421103131979823837166506394211527441983806250719 : Int) * 7 * 159350619062571431657406561391044726404320824068499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH4)) = N3.frac (159421103131979823837166506394211527441983806250719) (1115454333438000021601845929737313084830245768479493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1115454333438000021601845929737313084830245768479493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1115454333438000021601845929737313084830245768479493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (159421103131979823837166506394211527441983806250719 : Int) * 1115454333438000021601845929737313084830245768479493 = (159421103131979823837166506394211527441983806250719 : Int) * 1115454333438000021601845929737313084830245768479493 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH4)) = q11EdgeS005G017082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P02LogY ^ 2) 3 2 q11EdgeS005G017082P02LogH4 q11EdgeS005G017082P02LogH3 q11EdgeS005G017082P02LogH4_exact hBridge32
theorem q11EdgeS005G017082P02LogH2_exact : hsum (q11EdgeS005G017082P02LogY ^ 2) 2 4 = q11EdgeS005G017082P02LogH2 := by
  have hBridge1 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge8 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P02LogH2 = N3.frac (202250410322186082913369791517295835283825646780843438839244468656082835616) (1010841444177071480758391710044426515560773027626010781191876394659709755255) := by simp only [q11EdgeS005G017082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P02LogH3 = N3.frac (159421103131979823837166506394211527441983806250719) (1115454333438000021601845929737313084830245768479493) := by simp only [q11EdgeS005G017082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1115454333438000021601845929737313084830245768479493 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (202168288835414296151678342008885303112154605525202156238375278931941951051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (721172286615789347689 : Int) * (159421103131979823837166506394211527441983806250719 : Int) * (202168288835414296151678342008885303112154605525202156238375278931941951051 : Int) = (16424297354357352338289901682106434334208251128256520173837944828176913 : Int) * 1268700994227263457305449 * 1115454333438000021601845929737313084830245768479493 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH3) = N3.frac (16424297354357352338289901682106434334208251128256520173837944828176913) (202168288835414296151678342008885303112154605525202156238375278931941951051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (202168288835414296151678342008885303112154605525202156238375278931941951051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1010841444177071480758391710044426515560773027626010781191876394659709755255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 202168288835414296151678342008885303112154605525202156238375278931941951051 + (16424297354357352338289901682106434334208251128256520173837944828176913 : Int) * 5) * (1010841444177071480758391710044426515560773027626010781191876394659709755255 : Int) = (202250410322186082913369791517295835283825646780843438839244468656082835616 : Int) * 5 * 202168288835414296151678342008885303112154605525202156238375278931941951051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH3)) = N3.frac (202250410322186082913369791517295835283825646780843438839244468656082835616) (1010841444177071480758391710044426515560773027626010781191876394659709755255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1010841444177071480758391710044426515560773027626010781191876394659709755255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1010841444177071480758391710044426515560773027626010781191876394659709755255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (202250410322186082913369791517295835283825646780843438839244468656082835616 : Int) * 1010841444177071480758391710044426515560773027626010781191876394659709755255 = (202250410322186082913369791517295835283825646780843438839244468656082835616 : Int) * 1010841444177071480758391710044426515560773027626010781191876394659709755255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH3)) = q11EdgeS005G017082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P02LogY ^ 2) 2 3 q11EdgeS005G017082P02LogH3 q11EdgeS005G017082P02LogH2 q11EdgeS005G017082P02LogH3_exact hBridge32
theorem q11EdgeS005G017082P02LogH1_exact : hsum (q11EdgeS005G017082P02LogY ^ 2) 1 5 = q11EdgeS005G017082P02LogH1 := by
  have hBridge1 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge8 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P02LogH1 = N3.frac (427631039135405506261686728496309267352990919697710014440671503356645561563338768240098226579119589) (1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495) := by simp only [q11EdgeS005G017082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P02LogH2 = N3.frac (202250410322186082913369791517295835283825646780843438839244468656082835616) (1010841444177071480758391710044426515560773027626010781191876394659709755255) := by simp only [q11EdgeS005G017082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1010841444177071480758391710044426515560773027626010781191876394659709755255 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (721172286615789347689 : Int) * (202250410322186082913369791517295835283825646780843438839244468656082835616 : Int) * (1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 : Int) = (145857390881032582174151992833569698685189528485032788999383223917616525053883594001926056491424 : Int) * 1268700994227263457305449 * 1010841444177071480758391710044426515560773027626010781191876394659709755255 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH2) = N3.frac (145857390881032582174151992833569698685189528485032788999383223917616525053883594001926056491424) (1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 + (145857390881032582174151992833569698685189528485032788999383223917616525053883594001926056491424 : Int) * 3) * (1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 : Int) = (427631039135405506261686728496309267352990919697710014440671503356645561563338768240098226579119589 : Int) * 3 * 1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH2)) = N3.frac (427631039135405506261686728496309267352990919697710014440671503356645561563338768240098226579119589) (1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (427631039135405506261686728496309267352990919697710014440671503356645561563338768240098226579119589 : Int) * 1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 = (427631039135405506261686728496309267352990919697710014440671503356645561563338768240098226579119589 : Int) * 1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH2)) = q11EdgeS005G017082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P02LogY ^ 2) 1 4 q11EdgeS005G017082P02LogH2 q11EdgeS005G017082P02LogH1 q11EdgeS005G017082P02LogH2_exact hBridge32
theorem q11EdgeS005G017082P02LogH0_exact : hsum (q11EdgeS005G017082P02LogY ^ 2) 0 6 = q11EdgeS005G017082P02LogH0 := by
  have hBridge1 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge8 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P02LogH0 = N3.frac (1627361020944423008985028350220417296295227886733300889673479492779888871850329657271580260342972761380879539433066197893076) (1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255) := by simp only [q11EdgeS005G017082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P02LogH1 = N3.frac (427631039135405506261686728496309267352990919697710014440671503356645561563338768240098226579119589) (1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495) := by simp only [q11EdgeS005G017082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (721172286615789347689 : Int) * (427631039135405506261686728496309267352990919697710014440671503356645561563338768240098226579119589 : Int) * (1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 : Int) = (308395654321166491128488519450927572373552362082943742223065110310272628167506497562401306078104471344952227658231779821 : Int) * 1268700994227263457305449 * 1282455545233573421038537729510427092962917190507674944955016360398183835114854653938288901567884495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH1) = N3.frac (308395654321166491128488519450927572373552362082943742223065110310272628167506497562401306078104471344952227658231779821) (1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 + (308395654321166491128488519450927572373552362082943742223065110310272628167506497562401306078104471344952227658231779821 : Int) * 1) * (1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 : Int) = (1627361020944423008985028350220417296295227886733300889673479492779888871850329657271580260342972761380879539433066197893076 : Int) * 1 * 1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH1)) = N3.frac (1627361020944423008985028350220417296295227886733300889673479492779888871850329657271580260342972761380879539433066197893076) (1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1627361020944423008985028350220417296295227886733300889673479492779888871850329657271580260342972761380879539433066197893076 : Int) * 1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 = (1627361020944423008985028350220417296295227886733300889673479492779888871850329657271580260342972761380879539433066197893076 : Int) * 1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P02LogY ^ 2) * q11EdgeS005G017082P02LogH1)) = q11EdgeS005G017082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P02LogY ^ 2) 0 5 q11EdgeS005G017082P02LogH1 q11EdgeS005G017082P02LogH0 q11EdgeS005G017082P02LogH1_exact hBridge32
theorem q11EdgeS005G017082P02LogP0_exact : (q11EdgeS005G017082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P02LogP0 := by
  have hBridge1 : q11EdgeS005G017082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082P02LogP1_exact : (q11EdgeS005G017082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P02LogP1 := by
  have hBridge1 : q11EdgeS005G017082P02LogP1 = N3.frac (721172286615789347689) (1268700994227263457305449) := by simp only [q11EdgeS005G017082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge10 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (721172286615789347689 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1 * 1268700994227263457305449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P02LogP0 * (q11EdgeS005G017082P02LogY ^ 2)) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (721172286615789347689 : Int) * 1268700994227263457305449 = (721172286615789347689 : Int) * 1268700994227263457305449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P02LogP0 * (q11EdgeS005G017082P02LogY ^ 2)) = q11EdgeS005G017082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P02LogY ^ 2) 0 q11EdgeS005G017082P02LogP0 q11EdgeS005G017082P02LogP1 q11EdgeS005G017082P02LogP0_exact hBridge19
theorem q11EdgeS005G017082P02LogP2_exact : (q11EdgeS005G017082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P02LogP2 := by
  have hBridge1 : q11EdgeS005G017082P02LogP2 = N3.frac (520089466982646219513846414835244129640721) (1609602212753246784418248094859037640447685091601) := by simp only [q11EdgeS005G017082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P02LogP1 = N3.frac (721172286615789347689) (1268700994227263457305449) := by simp only [q11EdgeS005G017082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge10 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge9.trans hBridge8
  have hInt11 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1609602212753246784418248094859037640447685091601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (721172286615789347689 : Int) * (721172286615789347689 : Int) * (1609602212753246784418248094859037640447685091601 : Int) = (520089466982646219513846414835244129640721 : Int) * 1268700994227263457305449 * 1268700994227263457305449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P02LogP1 * (q11EdgeS005G017082P02LogY ^ 2)) = N3.frac (520089466982646219513846414835244129640721) (1609602212753246784418248094859037640447685091601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1609602212753246784418248094859037640447685091601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1609602212753246784418248094859037640447685091601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (520089466982646219513846414835244129640721 : Int) * 1609602212753246784418248094859037640447685091601 = (520089466982646219513846414835244129640721 : Int) * 1609602212753246784418248094859037640447685091601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P02LogP1 * (q11EdgeS005G017082P02LogY ^ 2)) = q11EdgeS005G017082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P02LogY ^ 2) 1 q11EdgeS005G017082P02LogP1 q11EdgeS005G017082P02LogP2 q11EdgeS005G017082P02LogP1_exact hBridge19
theorem q11EdgeS005G017082P02LogP3_exact : (q11EdgeS005G017082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P02LogP3 := by
  have hBridge1 : q11EdgeS005G017082P02LogP3 = N3.frac (375074110148662050069221846237130708835805397256732134521643769) (2042103927630447435875538808170558617294490964901031881195709888201433849) := by simp only [q11EdgeS005G017082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P02LogP2 = N3.frac (520089466982646219513846414835244129640721) (1609602212753246784418248094859037640447685091601) := by simp only [q11EdgeS005G017082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge10 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge9.trans hBridge8
  have hInt11 : (1609602212753246784418248094859037640447685091601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2042103927630447435875538808170558617294490964901031881195709888201433849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (520089466982646219513846414835244129640721 : Int) * (721172286615789347689 : Int) * (2042103927630447435875538808170558617294490964901031881195709888201433849 : Int) = (375074110148662050069221846237130708835805397256732134521643769 : Int) * 1609602212753246784418248094859037640447685091601 * 1268700994227263457305449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P02LogP2 * (q11EdgeS005G017082P02LogY ^ 2)) = N3.frac (375074110148662050069221846237130708835805397256732134521643769) (2042103927630447435875538808170558617294490964901031881195709888201433849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2042103927630447435875538808170558617294490964901031881195709888201433849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2042103927630447435875538808170558617294490964901031881195709888201433849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (375074110148662050069221846237130708835805397256732134521643769 : Int) * 2042103927630447435875538808170558617294490964901031881195709888201433849 = (375074110148662050069221846237130708835805397256732134521643769 : Int) * 2042103927630447435875538808170558617294490964901031881195709888201433849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P02LogP2 * (q11EdgeS005G017082P02LogY ^ 2)) = q11EdgeS005G017082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P02LogY ^ 2) 2 q11EdgeS005G017082P02LogP2 q11EdgeS005G017082P02LogP3 q11EdgeS005G017082P02LogP2_exact hBridge19
theorem q11EdgeS005G017082P02LogP4_exact : (q11EdgeS005G017082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P02LogP4 := by
  have hBridge1 : q11EdgeS005G017082P02LogP4 = N3.frac (270493053666293052113343915720207629362109155395806436526301944548273548564541399841) (2590819283300148325330379251536216349420034728298333222131346182622593606292635664521795760743201) := by simp only [q11EdgeS005G017082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P02LogP3 = N3.frac (375074110148662050069221846237130708835805397256732134521643769) (2042103927630447435875538808170558617294490964901031881195709888201433849) := by simp only [q11EdgeS005G017082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge10 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge9.trans hBridge8
  have hInt11 : (2042103927630447435875538808170558617294490964901031881195709888201433849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2590819283300148325330379251536216349420034728298333222131346182622593606292635664521795760743201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (375074110148662050069221846237130708835805397256732134521643769 : Int) * (721172286615789347689 : Int) * (2590819283300148325330379251536216349420034728298333222131346182622593606292635664521795760743201 : Int) = (270493053666293052113343915720207629362109155395806436526301944548273548564541399841 : Int) * 2042103927630447435875538808170558617294490964901031881195709888201433849 * 1268700994227263457305449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P02LogP3 * (q11EdgeS005G017082P02LogY ^ 2)) = N3.frac (270493053666293052113343915720207629362109155395806436526301944548273548564541399841) (2590819283300148325330379251536216349420034728298333222131346182622593606292635664521795760743201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2590819283300148325330379251536216349420034728298333222131346182622593606292635664521795760743201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2590819283300148325330379251536216349420034728298333222131346182622593606292635664521795760743201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (270493053666293052113343915720207629362109155395806436526301944548273548564541399841 : Int) * 2590819283300148325330379251536216349420034728298333222131346182622593606292635664521795760743201 = (270493053666293052113343915720207629362109155395806436526301944548273548564541399841 : Int) * 2590819283300148325330379251536216349420034728298333222131346182622593606292635664521795760743201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P02LogP3 * (q11EdgeS005G017082P02LogY ^ 2)) = q11EdgeS005G017082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P02LogY ^ 2) 3 q11EdgeS005G017082P02LogP3 q11EdgeS005G017082P02LogP4 q11EdgeS005G017082P02LogP3_exact hBridge19
theorem q11EdgeS005G017082P02LogP5_exact : (q11EdgeS005G017082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P02LogP5 := by
  have hBridge1 : q11EdgeS005G017082P02LogP5 = N3.frac (195072094026207982610069631251722405215576630098857242617585452630762729896455958106666217449524318317449) (3286975000586064328270504771113063371157281483578218072588396823574906261054873031866702745529080114968756741829107002249) := by simp only [q11EdgeS005G017082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P02LogP4 = N3.frac (270493053666293052113343915720207629362109155395806436526301944548273548564541399841) (2590819283300148325330379251536216349420034728298333222131346182622593606292635664521795760743201) := by simp only [q11EdgeS005G017082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge10 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge9.trans hBridge8
  have hInt11 : (2590819283300148325330379251536216349420034728298333222131346182622593606292635664521795760743201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3286975000586064328270504771113063371157281483578218072588396823574906261054873031866702745529080114968756741829107002249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (270493053666293052113343915720207629362109155395806436526301944548273548564541399841 : Int) * (721172286615789347689 : Int) * (3286975000586064328270504771113063371157281483578218072588396823574906261054873031866702745529080114968756741829107002249 : Int) = (195072094026207982610069631251722405215576630098857242617585452630762729896455958106666217449524318317449 : Int) * 2590819283300148325330379251536216349420034728298333222131346182622593606292635664521795760743201 * 1268700994227263457305449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P02LogP4 * (q11EdgeS005G017082P02LogY ^ 2)) = N3.frac (195072094026207982610069631251722405215576630098857242617585452630762729896455958106666217449524318317449) (3286975000586064328270504771113063371157281483578218072588396823574906261054873031866702745529080114968756741829107002249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3286975000586064328270504771113063371157281483578218072588396823574906261054873031866702745529080114968756741829107002249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3286975000586064328270504771113063371157281483578218072588396823574906261054873031866702745529080114968756741829107002249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (195072094026207982610069631251722405215576630098857242617585452630762729896455958106666217449524318317449 : Int) * 3286975000586064328270504771113063371157281483578218072588396823574906261054873031866702745529080114968756741829107002249 = (195072094026207982610069631251722405215576630098857242617585452630762729896455958106666217449524318317449 : Int) * 3286975000586064328270504771113063371157281483578218072588396823574906261054873031866702745529080114968756741829107002249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P02LogP4 * (q11EdgeS005G017082P02LogY ^ 2)) = q11EdgeS005G017082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P02LogY ^ 2) 4 q11EdgeS005G017082P02LogP4 q11EdgeS005G017082P02LogP5 q11EdgeS005G017082P02LogP4_exact hBridge19
theorem q11EdgeS005G017082P02LogP6_exact : (q11EdgeS005G017082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P02LogP6 := by
  have hBridge1 : q11EdgeS005G017082P02LogP6 = N3.frac (140680588103810672263078049870681122278102629601975348116748869689888028598740877023576220832468043779281978278458313736525361) (4170188451243699698534500936214036493796279879974471919778358243889725339124646420775485903206320939617478485179658528062897674094973419522954801) := by simp only [q11EdgeS005G017082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P02LogP5 = N3.frac (195072094026207982610069631251722405215576630098857242617585452630762729896455958106666217449524318317449) (3286975000586064328270504771113063371157281483578218072588396823574906261054873031866702745529080114968756741829107002249) := by simp only [q11EdgeS005G017082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge10 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge9.trans hBridge8
  have hInt11 : (3286975000586064328270504771113063371157281483578218072588396823574906261054873031866702745529080114968756741829107002249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4170188451243699698534500936214036493796279879974471919778358243889725339124646420775485903206320939617478485179658528062897674094973419522954801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (195072094026207982610069631251722405215576630098857242617585452630762729896455958106666217449524318317449 : Int) * (721172286615789347689 : Int) * (4170188451243699698534500936214036493796279879974471919778358243889725339124646420775485903206320939617478485179658528062897674094973419522954801 : Int) = (140680588103810672263078049870681122278102629601975348116748869689888028598740877023576220832468043779281978278458313736525361 : Int) * 3286975000586064328270504771113063371157281483578218072588396823574906261054873031866702745529080114968756741829107002249 * 1268700994227263457305449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P02LogP5 * (q11EdgeS005G017082P02LogY ^ 2)) = N3.frac (140680588103810672263078049870681122278102629601975348116748869689888028598740877023576220832468043779281978278458313736525361) (4170188451243699698534500936214036493796279879974471919778358243889725339124646420775485903206320939617478485179658528062897674094973419522954801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4170188451243699698534500936214036493796279879974471919778358243889725339124646420775485903206320939617478485179658528062897674094973419522954801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4170188451243699698534500936214036493796279879974471919778358243889725339124646420775485903206320939617478485179658528062897674094973419522954801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (140680588103810672263078049870681122278102629601975348116748869689888028598740877023576220832468043779281978278458313736525361 : Int) * 4170188451243699698534500936214036493796279879974471919778358243889725339124646420775485903206320939617478485179658528062897674094973419522954801 = (140680588103810672263078049870681122278102629601975348116748869689888028598740877023576220832468043779281978278458313736525361 : Int) * 4170188451243699698534500936214036493796279879974471919778358243889725339124646420775485903206320939617478485179658528062897674094973419522954801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P02LogP5 * (q11EdgeS005G017082P02LogY ^ 2)) = q11EdgeS005G017082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P02LogY ^ 2) 5 q11EdgeS005G017082P02LogP5 q11EdgeS005G017082P02LogP6 q11EdgeS005G017082P02LogP5_exact hBridge19
def q11EdgeS005G017082P02LogPositive : QI := ⟨((26219355407 : Rat) / 549755813888), ((1638709713 : Rat) / 34359738368)⟩
theorem q11EdgeS005G017082P02LogPositive_exact : logPos q11EdgeS005G017082P02LogArgument q11EdgeS005G017082P02LogK = q11EdgeS005G017082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082P02LogArgument q11EdgeS005G017082P02LogK q11EdgeS005G017082P02LogDown q11EdgeS005G017082P02LogUp q11EdgeS005G017082P02LogY q11EdgeS005G017082P02LogH0 q11EdgeS005G017082P02LogP6 q11EdgeS005G017082P02LogPositive
    q11EdgeS005G017082P02LogDown_exact q11EdgeS005G017082P02LogUp_exact q11EdgeS005G017082P02LogY_exact q11EdgeS005G017082P02LogH0_exact q11EdgeS005G017082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P02LogDown = N3.frac (576610465005) (549755813888) := by simp only [q11EdgeS005G017082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P02LogUp = N3.frac (1153220930011) (1099511627776) := by simp only [q11EdgeS005G017082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P02LogY = N3.frac (26854651117) (1126366278893) := by simp only [q11EdgeS005G017082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082P02LogH0 = N3.frac (1627361020944423008985028350220417296295227886733300889673479492779888871850329657271580260342972761380879539433066197893076) (1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255) := by simp only [q11EdgeS005G017082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P02LogP6 = N3.frac (140680588103810672263078049870681122278102629601975348116748869689888028598740877023576220832468043779281978278458313736525361) (4170188451243699698534500936214036493796279879974471919778358243889725339124646420775485903206320939617478485179658528062897674094973419522954801) := by simp only [q11EdgeS005G017082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (576610465005 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1126366278893 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1126366278893 ≤ (26854651117 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G017082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26854651117 : Int) * (1627361020944423008985028350220417296295227886733300889673479492779888871850329657271580260342972761380879539433066197893076 : Int) * (1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715 : Int) = (43702212458867409753160292621523396542160761530231988217966999826058036127571325187466470010774564269517611186078636717984236449965892 : Int) * 1126366278893 * 1627052625290101842493899861700966368722854334371217945931256427669578599222162150774017859036894656909534587205407966113255 := by decide +kernel
  have hBridge21 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogH0) = N3.frac (43702212458867409753160292621523396542160761530231988217966999826058036127571325187466470010774564269517611186078636717984236449965892) (1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (43702212458867409753160292621523396542160761530231988217966999826058036127571325187466470010774564269517611186078636717984236449965892 : Int) * (1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715 : Int) = (87404424917734819506320585243046793084321523060463976435933999652116072255142650374932940021549128539035222372157273435968472899931784 : Int) * 1 * 1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogH0)) = N3.frac (87404424917734819506320585243046793084321523060463976435933999652116072255142650374932940021549128539035222372157273435968472899931784) (1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4170188451243699698534500936214036493796279879974471919778358243889725339124646420775485903206320939617478485179658528062897674094973419522954801 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4697159648109928787348651704902229032912620447613210604113467384482760084465640494873215184188480894393646584175298424830599668625379852023814398398599315293 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26854651117 : Int) * (140680588103810672263078049870681122278102629601975348116748869689888028598740877023576220832468043779281978278458313736525361 : Int) * (4697159648109928787348651704902229032912620447613210604113467384482760084465640494873215184188480894393646584175298424830599668625379852023814398398599315293 : Int) = (3777928112462216181846189869817868505936462366681324547709913879826038990814104637954740794113276621744099679433570292022517229477478237 : Int) * 1126366278893 * 4170188451243699698534500936214036493796279879974471919778358243889725339124646420775485903206320939617478485179658528062897674094973419522954801 := by decide +kernel
  have hBridge31 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogP6) = N3.frac (3777928112462216181846189869817868505936462366681324547709913879826038990814104637954740794113276621744099679433570292022517229477478237) (4697159648109928787348651704902229032912620447613210604113467384482760084465640494873215184188480894393646584175298424830599668625379852023814398398599315293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1126366278893 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (26854651117 : Int) * (26854651117 : Int) * (1268700994227263457305449 : Int) = (721172286615789347689 : Int) * 1126366278893 * 1126366278893 := by decide +kernel
  have hBridge36 : (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) = N3.frac (721172286615789347689) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G017082P02LogY ^ 2) = (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogY) := pow_two q11EdgeS005G017082P02LogY
  have hBridge38 : (q11EdgeS005G017082P02LogY ^ 2) = N3.frac (721172286615789347689) (1268700994227263457305449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1268700994227263457305449 - (721172286615789347689 : Int) * 1) * (1268700994227263457305449 : Int) = (1267979821940647667957760 : Int) * 1 * 1268700994227263457305449 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G017082P02LogY ^ 2)) = N3.frac (1267979821940647667957760) (1268700994227263457305449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4697159648109928787348651704902229032912620447613210604113467384482760084465640494873215184188480894393646584175298424830599668625379852023814398398599315293 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1268700994227263457305449 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4694489624692716855184209775040650258092533865267214509418949896501535787951359055023869845739150298357923630802398474843855983896373199217614385028865720320 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1267979821940647667957760 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3777928112462216181846189869817868505936462366681324547709913879826038990814104637954740794113276621744099679433570292022517229477478237 : Int) * 1268700994227263457305449 * (4694489624692716855184209775040650258092533865267214509418949896501535787951359055023869845739150298357923630802398474843855983896373199217614385028865720320 : Int) = (3777928112462216181846189869817868505936462366681324547709913879826038990814104637954740794113276621744099679433570292022517229477478237 : Int) * 4697159648109928787348651704902229032912620447613210604113467384482760084465640494873215184188480894393646584175298424830599668625379852023814398398599315293 * (1267979821940647667957760 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogP6) / ((1 : Rat) - (q11EdgeS005G017082P02LogY ^ 2))) = N3.frac (3777928112462216181846189869817868505936462366681324547709913879826038990814104637954740794113276621744099679433570292022517229477478237) (4694489624692716855184209775040650258092533865267214509418949896501535787951359055023869845739150298357923630802398474843855983896373199217614385028865720320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4694489624692716855184209775040650258092533865267214509418949896501535787951359055023869845739150298357923630802398474843855983896373199217614385028865720320 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2347244812346358427592104887520325129046266932633607254709474948250767893975679527511934922869575149178961815401199237421927991948186599608807192514432860160 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (3777928112462216181846189869817868505936462366681324547709913879826038990814104637954740794113276621744099679433570292022517229477478237 : Int) * (2347244812346358427592104887520325129046266932633607254709474948250767893975679527511934922869575149178961815401199237421927991948186599608807192514432860160 : Int) = (3777928112462216181846189869817868505936462366681324547709913879826038990814104637954740794113276621744099679433570292022517229477478237 : Int) * 1 * 4694489624692716855184209775040650258092533865267214509418949896501535787951359055023869845739150298357923630802398474843855983896373199217614385028865720320 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogP6) / ((1 : Rat) - (q11EdgeS005G017082P02LogY ^ 2)))) = N3.frac (3777928112462216181846189869817868505936462366681324547709913879826038990814104637954740794113276621744099679433570292022517229477478237) (2347244812346358427592104887520325129046266932633607254709474948250767893975679527511934922869575149178961815401199237421927991948186599608807192514432860160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G017082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G017082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G017082P02LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G017082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1153220930011 : Int) * 549755813888 - (576610465005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G017082P02LogUp - q11EdgeS005G017082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1153220930010 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (576610465005 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1153220930010 : Int) = (1 : Int) * 1099511627776 * (576610465005 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G017082P02LogUp - q11EdgeS005G017082P02LogDown) / q11EdgeS005G017082P02LogDown) = N3.frac (1) (1153220930010) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2347244812346358427592104887520325129046266932633607254709474948250767893975679527511934922869575149178961815401199237421927991948186599608807192514432860160 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((87404424917734819506320585243046793084321523060463976435933999652116072255142650374932940021549128539035222372157273435968472899931784 : Int) * 2347244812346358427592104887520325129046266932633607254709474948250767893975679527511934922869575149178961815401199237421927991948186599608807192514432860160 - (3777928112462216181846189869817868505936462366681324547709913879826038990814104637954740794113276621744099679433570292022517229477478237 : Int) * 1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715) * (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 : Int) = (1231411634933490051415643579069470790699716803939045185405095937800932867523199687751770286278715629909706327901516942271144668227130976937056595846709888769 : Int) * 1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715 * 2347244812346358427592104887520325129046266932633607254709474948250767893975679527511934922869575149178961815401199237421927991948186599608807192514432860160 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogP6) / ((1 : Rat) - (q11EdgeS005G017082P02LogY ^ 2))))) = N3.frac (1231411634933490051415643579069470790699716803939045185405095937800932867523199687751770286278715629909706327901516942271144668227130976937056595846709888769) (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G017082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1231411634933490051415643579069470790699716803939045185405095937800932867523199687751770286278715629909706327901516942271144668227130976937056595846709888769 : Int) * 1 + (0 : Int) * 25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760) * (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 : Int) = (1231411634933490051415643579069470790699716803939045185405095937800932867523199687751770286278715629909706327901516942271144668227130976937056595846709888769 : Int) * 25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogP6) / ((1 : Rat) - (q11EdgeS005G017082P02LogY ^ 2))))) + ((q11EdgeS005G017082P02LogK : Rat) * L2.lo)) = N3.frac (1231411634933490051415643579069470790699716803939045185405095937800932867523199687751770286278715629909706327901516942271144668227130976937056595846709888769) (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2347244812346358427592104887520325129046266932633607254709474948250767893975679527511934922869575149178961815401199237421927991948186599608807192514432860160 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8606564311936647567837717920907858806502978752989893267268074810252815611244158267543761383855108880322859989804397203880402637143350865232293039219587153920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((87404424917734819506320585243046793084321523060463976435933999652116072255142650374932940021549128539035222372157273435968472899931784 : Int) * 2347244812346358427592104887520325129046266932633607254709474948250767893975679527511934922869575149178961815401199237421927991948186599608807192514432860160 + (3777928112462216181846189869817868505936462366681324547709913879826038990814104637954740794113276621744099679433570292022517229477478237 : Int) * 1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715) * (8606564311936647567837717920907858806502978752989893267268074810252815611244158267543761383855108880322859989804397203880402637143350865232293039219587153920 : Int) = (410470544977830017166252665847879848900110993691679430845232703289307335857605931035981048025541977314903541790669675983171620391556507787183991631738136661 : Int) * 1832657211111098676954857170275884814240500017411385148678892172014371450543254165985196115630113647501226384323036178636966474554026715 * 2347244812346358427592104887520325129046266932633607254709474948250767893975679527511934922869575149178961815401199237421927991948186599608807192514432860160 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogP6) / ((1 : Rat) - (q11EdgeS005G017082P02LogY ^ 2))))) = N3.frac (410470544977830017166252665847879848900110993691679430845232703289307335857605931035981048025541977314903541790669675983171620391556507787183991631738136661) (8606564311936647567837717920907858806502978752989893267268074810252815611244158267543761383855108880322859989804397203880402637143350865232293039219587153920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8606564311936647567837717920907858806502978752989893267268074810252815611244158267543761383855108880322859989804397203880402637143350865232293039219587153920 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1153220930010 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((410470544977830017166252665847879848900110993691679430845232703289307335857605931035981048025541977314903541790669675983171620391556507787183991631738136661 : Int) * 1153220930010 + (1 : Int) * 8606564311936647567837717920907858806502978752989893267268074810252815611244158267543761383855108880322859989804397203880402637143350865232293039219587153920) * (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 : Int) = (1231411634955879250535915648431177268768773240131752198750010870164130902105972301401857762604831223853766831732986206802662644247865853643814619307048188159 : Int) * 8606564311936647567837717920907858806502978752989893267268074810252815611244158267543761383855108880322859989804397203880402637143350865232293039219587153920 * 1153220930010 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogP6) / ((1 : Rat) - (q11EdgeS005G017082P02LogY ^ 2))))) + ((q11EdgeS005G017082P02LogUp - q11EdgeS005G017082P02LogDown) / q11EdgeS005G017082P02LogDown)) = N3.frac (1231411634955879250535915648431177268768773240131752198750010870164130902105972301401857762604831223853766831732986206802662644247865853643814619307048188159) (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G017082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1231411634955879250535915648431177268768773240131752198750010870164130902105972301401857762604831223853766831732986206802662644247865853643814619307048188159 : Int) * 1 + (0 : Int) * 25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760) * (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 : Int) = (1231411634955879250535915648431177268768773240131752198750010870164130902105972301401857762604831223853766831732986206802662644247865853643814619307048188159 : Int) * 25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogP6) / ((1 : Rat) - (q11EdgeS005G017082P02LogY ^ 2))))) + ((q11EdgeS005G017082P02LogUp - q11EdgeS005G017082P02LogDown) / q11EdgeS005G017082P02LogDown)) + ((q11EdgeS005G017082P02LogK : Rat) * L2.hi)) = N3.frac (1231411634955879250535915648431177268768773240131752198750010870164130902105972301401857762604831223853766831732986206802662644247865853643814619307048188159) (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 : Nat) := by decide +kernel
  have hInt113 : (52438710814 : Int) * 25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 ≤ (1231411634933490051415643579069470790699716803939045185405095937800932867523199687751770286278715629909706327901516942271144668227130976937056595846709888769 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1231411634933490051415643579069470790699716803939045185405095937800932867523199687751770286278715629909706327901516942271144668227130976937056595846709888769 : Int) * 1099511627776 < ((52438710814 : Int)+1) * 25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogP6) / ((1 : Rat) - (q11EdgeS005G017082P02LogY ^ 2))))) + ((q11EdgeS005G017082P02LogK : Rat) * L2.lo))) = N3.frac (52438710814) 1099511627776 := root129_rdn_cert (52438710814 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 : Nat) := by decide +kernel
  have hInt117 : ((52438710816 : Int)-1) * 25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 < (1231411634955879250535915648431177268768773240131752198750010870164130902105972301401857762604831223853766831732986206802662644247865853643814619307048188159 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1231411634955879250535915648431177268768773240131752198750010870164130902105972301401857762604831223853766831732986206802662644247865853643814619307048188159 : Int) * 1099511627776 ≤ (52438710816 : Int) * 25819692935809942703513153762723576419508936258969679801804224430758446833732474802631284151565326640968579969413191611641207911430052595696879117658761461760 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogP6) / ((1 : Rat) - (q11EdgeS005G017082P02LogY ^ 2))))) + ((q11EdgeS005G017082P02LogUp - q11EdgeS005G017082P02LogDown) / q11EdgeS005G017082P02LogDown)) + ((q11EdgeS005G017082P02LogK : Rat) * L2.hi))) = N3.frac (52438710816) 1099511627776 := root129_rup_cert (52438710816 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G017082P02LogPositive.lo = N3.frac (26219355407) (549755813888) := by simp only [q11EdgeS005G017082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G017082P02LogPositive.hi = N3.frac (1638709713) (34359738368) := by simp only [q11EdgeS005G017082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (52438710814 : Int) * 549755813888 = (26219355407 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogP6) / ((1 : Rat) - (q11EdgeS005G017082P02LogY ^ 2))))) + ((q11EdgeS005G017082P02LogK : Rat) * L2.lo))) = q11EdgeS005G017082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (52438710816 : Int) * 34359738368 = (1638709713 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P02LogY * q11EdgeS005G017082P02LogP6) / ((1 : Rat) - (q11EdgeS005G017082P02LogY ^ 2))))) + ((q11EdgeS005G017082P02LogUp - q11EdgeS005G017082P02LogDown) / q11EdgeS005G017082P02LogDown)) + ((q11EdgeS005G017082P02LogK : Rat) * L2.hi))) = q11EdgeS005G017082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G017082P02LogValue : QI := ⟨((26219355407 : Rat) / 549755813888), ((1638709713 : Rat) / 34359738368)⟩
theorem q11EdgeS005G017082P02LogValue_exact : logI q11EdgeS005G017082P02LogArgument = q11EdgeS005G017082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082P02LogArgument q11EdgeS005G017082P02LogK q11EdgeS005G017082P02LogPositive q11EdgeS005G017082P02LogValue q11EdgeS005G017082P02LogK_exact q11EdgeS005G017082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P02LogArgument = N3.frac (21639824585242319723567782557908882159538761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20631986582389615662979396202888244025000000 < (21639824585242319723567782557908882159538761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P02LogPositive.lo = N3.frac (26219355407) (549755813888) := by simp only [q11EdgeS005G017082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082P02LogPositive.hi = N3.frac (1638709713) (34359738368) := by simp only [q11EdgeS005G017082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082P02LogValue.lo = N3.frac (26219355407) (549755813888) := by simp only [q11EdgeS005G017082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082P02LogValue.hi = N3.frac (1638709713) (34359738368) := by simp only [q11EdgeS005G017082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (26219355407 : Int) * 549755813888 = (26219355407 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082P02LogPositive.lo = q11EdgeS005G017082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1638709713 : Int) * 34359738368 = (1638709713 : Int) * 34359738368 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082P02LogPositive.hi = q11EdgeS005G017082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082P02AtanMagnitude : Rat := ((242382519842730913181 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082P02AtanReduced : Rat := ((242382519842730913181 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082P02AtanRatio : Rat := ((242382519842730913181 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082P02AtanDown : Rat := ((28683661389 : Rat) / 549755813888)
def q11EdgeS005G017082P02AtanUp : Rat := ((57367322779 : Rat) / 1099511627776)
def q11EdgeS005G017082P02AtanIndex : Nat := 0
theorem q11EdgeS005G017082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082P02AtanArgument = q11EdgeS005G017082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082P02AtanArgument = N3.frac (242382519842730913181) (4645543595675000000000) := by simp only [q11EdgeS005G017082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4645543595675000000000 ≤ (242382519842730913181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G017082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082P02AtanMagnitude = N3.frac (242382519842730913181) (4645543595675000000000) := by simp only [q11EdgeS005G017082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (242382519842730913181 : Int) * 4645543595675000000000 = (242382519842730913181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P02AtanArgument = q11EdgeS005G017082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082P02AtanMagnitude = q11EdgeS005G017082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G017082P02AtanMagnitude = N3.frac (242382519842730913181) (4645543595675000000000) := by simp only [q11EdgeS005G017082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (242382519842730913181 : Int) * 1 ≤ (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082P02AtanReduced = N3.frac (242382519842730913181) (4645543595675000000000) := by simp only [q11EdgeS005G017082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (242382519842730913181 : Int) * 4645543595675000000000 = (242382519842730913181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P02AtanMagnitude = q11EdgeS005G017082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082P02AtanIndex_exact : atIdx q11EdgeS005G017082P02AtanReduced = q11EdgeS005G017082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G017082P02AtanReduced = N3.frac (242382519842730913181) (4645543595675000000000) := by simp only [q11EdgeS005G017082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (242382519842730913181 : Int) * 8 < (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G017082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G017082P02AtanIndex]
theorem q11EdgeS005G017082P02AtanRatio_exact : (q11EdgeS005G017082P02AtanReduced - (q11EdgeS005G017082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082P02AtanReduced * ((q11EdgeS005G017082P02AtanIndex : Rat) / 4)) = q11EdgeS005G017082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G017082P02AtanReduced = N3.frac (242382519842730913181) (4645543595675000000000) := by simp only [q11EdgeS005G017082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G017082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G017082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G017082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((242382519842730913181 : Int) * 1 - (0 : Int) * 4645543595675000000000) * (4645543595675000000000 : Int) = (242382519842730913181 : Int) * 4645543595675000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082P02AtanReduced - ((q11EdgeS005G017082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (242382519842730913181) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (242382519842730913181 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4645543595675000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P02AtanReduced * ((q11EdgeS005G017082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082P02AtanReduced * ((q11EdgeS005G017082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (242382519842730913181 : Int) * 1 * (4645543595675000000000 : Int) = (242382519842730913181 : Int) * 4645543595675000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082P02AtanReduced - ((q11EdgeS005G017082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P02AtanReduced * ((q11EdgeS005G017082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (242382519842730913181) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082P02AtanRatio = N3.frac (242382519842730913181) (4645543595675000000000) := by simp only [q11EdgeS005G017082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (242382519842730913181 : Int) * 4645543595675000000000 = (242382519842730913181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082P02AtanReduced - ((q11EdgeS005G017082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P02AtanReduced * ((q11EdgeS005G017082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082P02AtanDown_exact : rdn q11EdgeS005G017082P02AtanRatio = q11EdgeS005G017082P02AtanDown := by
  have hBridge1 : q11EdgeS005G017082P02AtanRatio = N3.frac (242382519842730913181) (4645543595675000000000) := by simp only [q11EdgeS005G017082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4645543595675000000000 : Nat) := by decide +kernel
  have hInt3 : (57367322778 : Int) * 4645543595675000000000 ≤ (242382519842730913181 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (242382519842730913181 : Int) * 1099511627776 < ((57367322778 : Int)+1) * 4645543595675000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082P02AtanRatio) = N3.frac (57367322778) 1099511627776 := root129_rdn_cert (57367322778 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (57367322778 : Int) * 549755813888 = (28683661389 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082P02AtanRatio) = q11EdgeS005G017082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082P02AtanUp_exact : rup q11EdgeS005G017082P02AtanRatio = q11EdgeS005G017082P02AtanUp := by
  have hBridge1 : q11EdgeS005G017082P02AtanRatio = N3.frac (242382519842730913181) (4645543595675000000000) := by simp only [q11EdgeS005G017082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4645543595675000000000 : Nat) := by decide +kernel
  have hInt3 : ((57367322779 : Int)-1) * 4645543595675000000000 < (242382519842730913181 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (242382519842730913181 : Int) * 1099511627776 ≤ (57367322779 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082P02AtanRatio) = N3.frac (57367322779) 1099511627776 := root129_rup_cert (57367322779 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P02AtanUp = N3.frac (57367322779) (1099511627776) := by simp only [q11EdgeS005G017082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (57367322779 : Int) * 1099511627776 = (57367322779 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082P02AtanRatio) = q11EdgeS005G017082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082P02AtanH0 : Rat := ((969985886315701615424394213911888382148046634890455176526815191456351510705798766132534424646013619305493604430551426053 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G017082P02AtanH1 : Rat := ((3207087566059277250784395627581018080338184139126886583476661753997698563901440468044489210050441 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G017082P02AtanH2 : Rat := ((2121613171385959875546043389560435718077425690775398411487213001869161013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G017082P02AtanH3 : Rat := ((1002659675433762468183904760620505015520950353911 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G017082P02AtanH4 : Rat := ((3317141232064120945758095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G017082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P02AtanP1 : Rat := ((822752430678809409321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G017082P02AtanP2 : Rat := ((676921562187889082512217014242724921681041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G017082P02AtanP3 : Rat := ((556938860668982584992806609675529201338906515887423427574383161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G017082P02AtanP4 : Rat := ((458222801354892186469135958055605895685375170118161245861332750468215487309338843681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G017082P02AtanP5 : Rat := ((377003923607190787930623013081380194082436206399335213850427888564072670166554336457329366916140763350601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G017082P02AtanP6 : Rat := ((310180894523264396939031341809966125872496954783561458426605978616744173155404465145183335761067262546254305621341509640351921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G017082P02AtanH6_exact : hsum (-q11EdgeS005G017082P02AtanDown ^ 2) 6 0 = q11EdgeS005G017082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge8 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (-822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082P02AtanH5_exact : hsum (-q11EdgeS005G017082P02AtanDown ^ 2) 5 1 = q11EdgeS005G017082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge8 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (-822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-822752430678809409321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH6)) = q11EdgeS005G017082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P02AtanDown ^ 2) 5 0 q11EdgeS005G017082P02AtanH6 q11EdgeS005G017082P02AtanH5 q11EdgeS005G017082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_81aa2d677baefe9a : q11EdgeS005G017082P02AtanH4 = N3.frac (3317141232064120945758095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanH4_exact : hsum (-q11EdgeS005G017082P02AtanDown ^ 2) 4 2 = q11EdgeS005G017082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge8 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (-822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P02AtanH4 = N3.frac (3317141232064120945758095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_81aa2d677baefe9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-822752430678809409321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-822752430678809409321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH5) = N3.frac (-822752430678809409321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-822752430678809409321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317141232064120945758095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH5)) = N3.frac (3317141232064120945758095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317141232064120945758095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317141232064120945758095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH5)) = q11EdgeS005G017082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P02AtanDown ^ 2) 4 1 q11EdgeS005G017082P02AtanH5 q11EdgeS005G017082P02AtanH4 q11EdgeS005G017082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b3ee24f378eb646c : q11EdgeS005G017082P02AtanH3 = N3.frac (1002659675433762468183904760620505015520950353911) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanH3_exact : hsum (-q11EdgeS005G017082P02AtanDown ^ 2) 3 3 = q11EdgeS005G017082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge8 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (-822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P02AtanH3 = N3.frac (1002659675433762468183904760620505015520950353911) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3ee24f378eb646c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P02AtanH4 = N3.frac (3317141232064120945758095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_81aa2d677baefe9a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-822752430678809409321 : Int) * (3317141232064120945758095 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-303242890176184011589794553134222927500467055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH4) = N3.frac (-303242890176184011589794553134222927500467055) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-303242890176184011589794553134222927500467055 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002659675433762468183904760620505015520950353911 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH4)) = N3.frac (1002659675433762468183904760620505015520950353911) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002659675433762468183904760620505015520950353911 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002659675433762468183904760620505015520950353911 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH4)) = q11EdgeS005G017082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P02AtanDown ^ 2) 3 2 q11EdgeS005G017082P02AtanH4 q11EdgeS005G017082P02AtanH3 q11EdgeS005G017082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d36e94ed36c6586c : q11EdgeS005G017082P02AtanH2 = N3.frac (2121613171385959875546043389560435718077425690775398411487213001869161013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanH2_exact : hsum (-q11EdgeS005G017082P02AtanDown ^ 2) 2 4 = q11EdgeS005G017082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge8 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (-822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P02AtanH2 = N3.frac (2121613171385959875546043389560435718077425690775398411487213001869161013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d36e94ed36c6586c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P02AtanH3 = N3.frac (1002659675433762468183904760620505015520950353911) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3ee24f378eb646c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-822752430678809409321 : Int) * (1002659675433762468183904760620505015520950353911 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-824940685106754196772283204177624255503174530616129500568891812204431 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH3) = N3.frac (-824940685106754196772283204177624255503174530616129500568891812204431) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-824940685106754196772283204177624255503174530616129500568891812204431 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121613171385959875546043389560435718077425690775398411487213001869161013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH3)) = N3.frac (2121613171385959875546043389560435718077425690775398411487213001869161013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121613171385959875546043389560435718077425690775398411487213001869161013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121613171385959875546043389560435718077425690775398411487213001869161013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH3)) = q11EdgeS005G017082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P02AtanDown ^ 2) 2 3 q11EdgeS005G017082P02AtanH3 q11EdgeS005G017082P02AtanH2 q11EdgeS005G017082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6f4eb9928166f21e : q11EdgeS005G017082P02AtanH1 = N3.frac (3207087566059277250784395627581018080338184139126886583476661753997698563901440468044489210050441) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanH1_exact : hsum (-q11EdgeS005G017082P02AtanDown ^ 2) 1 5 = q11EdgeS005G017082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge8 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (-822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P02AtanH1 = N3.frac (3207087566059277250784395627581018080338184139126886583476661753997698563901440468044489210050441) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6f4eb9928166f21e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P02AtanH2 = N3.frac (2121613171385959875546043389560435718077425690775398411487213001869161013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d36e94ed36c6586c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-822752430678809409321 : Int) * (2121613171385959875546043389560435718077425690775398411487213001869161013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1745562393717975939164161737678301504513152982849415442168763005395523524450328046160372002173 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH2) = N3.frac (-1745562393717975939164161737678301504513152982849415442168763005395523524450328046160372002173) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1745562393717975939164161737678301504513152982849415442168763005395523524450328046160372002173 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3207087566059277250784395627581018080338184139126886583476661753997698563901440468044489210050441 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH2)) = N3.frac (3207087566059277250784395627581018080338184139126886583476661753997698563901440468044489210050441) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3207087566059277250784395627581018080338184139126886583476661753997698563901440468044489210050441 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3207087566059277250784395627581018080338184139126886583476661753997698563901440468044489210050441 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH2)) = q11EdgeS005G017082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P02AtanDown ^ 2) 1 4 q11EdgeS005G017082P02AtanH2 q11EdgeS005G017082P02AtanH1 q11EdgeS005G017082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a2735bb44ca245ce : q11EdgeS005G017082P02AtanH0 = N3.frac (969985886315701615424394213911888382148046634890455176526815191456351510705798766132534424646013619305493604430551426053) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanH0_exact : hsum (-q11EdgeS005G017082P02AtanDown ^ 2) 0 6 = q11EdgeS005G017082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge8 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (-822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P02AtanH0 = N3.frac (969985886315701615424394213911888382148046634890455176526815191456351510705798766132534424646013619305493604430551426053) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a2735bb44ca245ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P02AtanH1 = N3.frac (3207087566059277250784395627581018080338184139126886583476661753997698563901440468044489210050441) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6f4eb9928166f21e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-822752430678809409321 : Int) * (3207087566059277250784395627581018080338184139126886583476661753997698563901440468044489210050441 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-879546363458352366161334155650262009118140733813429371430758024263073743892503332713095874350702083981709250608520187 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH1) = N3.frac (-879546363458352366161334155650262009118140733813429371430758024263073743892503332713095874350702083981709250608520187) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-879546363458352366161334155650262009118140733813429371430758024263073743892503332713095874350702083981709250608520187 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969985886315701615424394213911888382148046634890455176526815191456351510705798766132534424646013619305493604430551426053 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH1)) = N3.frac (969985886315701615424394213911888382148046634890455176526815191456351510705798766132534424646013619305493604430551426053) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969985886315701615424394213911888382148046634890455176526815191456351510705798766132534424646013619305493604430551426053 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969985886315701615424394213911888382148046634890455176526815191456351510705798766132534424646013619305493604430551426053 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P02AtanDown ^ 2)) * q11EdgeS005G017082P02AtanH1)) = q11EdgeS005G017082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P02AtanDown ^ 2) 0 5 q11EdgeS005G017082P02AtanH1 q11EdgeS005G017082P02AtanH0 q11EdgeS005G017082P02AtanH1_exact hBridge33
theorem q11EdgeS005G017082P02AtanP0_exact : (q11EdgeS005G017082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G017082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_de9ab171ab9617a8 : q11EdgeS005G017082P02AtanP1 = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanP1_exact : (q11EdgeS005G017082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G017082P02AtanP1 = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_de9ab171ab9617a8
  have hBridge2 : q11EdgeS005G017082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge10 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (822752430678809409321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P02AtanP0 * (q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (822752430678809409321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (822752430678809409321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P02AtanP0 * (q11EdgeS005G017082P02AtanDown ^ 2)) = q11EdgeS005G017082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P02AtanDown ^ 2) 0 q11EdgeS005G017082P02AtanP0 q11EdgeS005G017082P02AtanP1 q11EdgeS005G017082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c72ec067fecf683c : q11EdgeS005G017082P02AtanP2 = N3.frac (676921562187889082512217014242724921681041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanP2_exact : (q11EdgeS005G017082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G017082P02AtanP2 = N3.frac (676921562187889082512217014242724921681041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c72ec067fecf683c
  have hBridge2 : q11EdgeS005G017082P02AtanP1 = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_de9ab171ab9617a8
  have hBridge3 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge10 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (822752430678809409321 : Int) * (822752430678809409321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (676921562187889082512217014242724921681041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P02AtanP1 * (q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (676921562187889082512217014242724921681041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (676921562187889082512217014242724921681041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (676921562187889082512217014242724921681041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P02AtanP1 * (q11EdgeS005G017082P02AtanDown ^ 2)) = q11EdgeS005G017082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P02AtanDown ^ 2) 1 q11EdgeS005G017082P02AtanP1 q11EdgeS005G017082P02AtanP2 q11EdgeS005G017082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bb46da501fb94040 : q11EdgeS005G017082P02AtanP3 = N3.frac (556938860668982584992806609675529201338906515887423427574383161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanP3_exact : (q11EdgeS005G017082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G017082P02AtanP3 = N3.frac (556938860668982584992806609675529201338906515887423427574383161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bb46da501fb94040
  have hBridge2 : q11EdgeS005G017082P02AtanP2 = N3.frac (676921562187889082512217014242724921681041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c72ec067fecf683c
  have hBridge3 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge10 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (676921562187889082512217014242724921681041 : Int) * (822752430678809409321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (556938860668982584992806609675529201338906515887423427574383161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P02AtanP2 * (q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (556938860668982584992806609675529201338906515887423427574383161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (556938860668982584992806609675529201338906515887423427574383161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (556938860668982584992806609675529201338906515887423427574383161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P02AtanP2 * (q11EdgeS005G017082P02AtanDown ^ 2)) = q11EdgeS005G017082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P02AtanDown ^ 2) 2 q11EdgeS005G017082P02AtanP2 q11EdgeS005G017082P02AtanP3 q11EdgeS005G017082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1751dd6048e1f79c : q11EdgeS005G017082P02AtanP4 = N3.frac (458222801354892186469135958055605895685375170118161245861332750468215487309338843681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanP4_exact : (q11EdgeS005G017082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G017082P02AtanP4 = N3.frac (458222801354892186469135958055605895685375170118161245861332750468215487309338843681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1751dd6048e1f79c
  have hBridge2 : q11EdgeS005G017082P02AtanP3 = N3.frac (556938860668982584992806609675529201338906515887423427574383161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bb46da501fb94040
  have hBridge3 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge10 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (556938860668982584992806609675529201338906515887423427574383161 : Int) * (822752430678809409321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (458222801354892186469135958055605895685375170118161245861332750468215487309338843681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P02AtanP3 * (q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (458222801354892186469135958055605895685375170118161245861332750468215487309338843681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (458222801354892186469135958055605895685375170118161245861332750468215487309338843681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (458222801354892186469135958055605895685375170118161245861332750468215487309338843681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P02AtanP3 * (q11EdgeS005G017082P02AtanDown ^ 2)) = q11EdgeS005G017082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P02AtanDown ^ 2) 3 q11EdgeS005G017082P02AtanP3 q11EdgeS005G017082P02AtanP4 q11EdgeS005G017082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b7f10702c05bd5d3 : q11EdgeS005G017082P02AtanP5 = N3.frac (377003923607190787930623013081380194082436206399335213850427888564072670166554336457329366916140763350601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanP5_exact : (q11EdgeS005G017082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G017082P02AtanP5 = N3.frac (377003923607190787930623013081380194082436206399335213850427888564072670166554336457329366916140763350601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b7f10702c05bd5d3
  have hBridge2 : q11EdgeS005G017082P02AtanP4 = N3.frac (458222801354892186469135958055605895685375170118161245861332750468215487309338843681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1751dd6048e1f79c
  have hBridge3 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge10 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (458222801354892186469135958055605895685375170118161245861332750468215487309338843681 : Int) * (822752430678809409321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (377003923607190787930623013081380194082436206399335213850427888564072670166554336457329366916140763350601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P02AtanP4 * (q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (377003923607190787930623013081380194082436206399335213850427888564072670166554336457329366916140763350601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (377003923607190787930623013081380194082436206399335213850427888564072670166554336457329366916140763350601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (377003923607190787930623013081380194082436206399335213850427888564072670166554336457329366916140763350601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P02AtanP4 * (q11EdgeS005G017082P02AtanDown ^ 2)) = q11EdgeS005G017082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P02AtanDown ^ 2) 4 q11EdgeS005G017082P02AtanP4 q11EdgeS005G017082P02AtanP5 q11EdgeS005G017082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4d9fa5e33a0c32b9 : q11EdgeS005G017082P02AtanP6 = N3.frac (310180894523264396939031341809966125872496954783561458426605978616744173155404465145183335761067262546254305621341509640351921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanP6_exact : (q11EdgeS005G017082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G017082P02AtanP6 = N3.frac (310180894523264396939031341809966125872496954783561458426605978616744173155404465145183335761067262546254305621341509640351921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4d9fa5e33a0c32b9
  have hBridge2 : q11EdgeS005G017082P02AtanP5 = N3.frac (377003923607190787930623013081380194082436206399335213850427888564072670166554336457329366916140763350601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b7f10702c05bd5d3
  have hBridge3 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28683661389 : Int) * (28683661389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (822752430678809409321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P02AtanDown ^ 2) = (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanDown) := pow_two q11EdgeS005G017082P02AtanDown
  have hBridge10 : (q11EdgeS005G017082P02AtanDown ^ 2) = N3.frac (822752430678809409321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (377003923607190787930623013081380194082436206399335213850427888564072670166554336457329366916140763350601 : Int) * (822752430678809409321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (310180894523264396939031341809966125872496954783561458426605978616744173155404465145183335761067262546254305621341509640351921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P02AtanP5 * (q11EdgeS005G017082P02AtanDown ^ 2)) = N3.frac (310180894523264396939031341809966125872496954783561458426605978616744173155404465145183335761067262546254305621341509640351921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310180894523264396939031341809966125872496954783561458426605978616744173155404465145183335761067262546254305621341509640351921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (310180894523264396939031341809966125872496954783561458426605978616744173155404465145183335761067262546254305621341509640351921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P02AtanP5 * (q11EdgeS005G017082P02AtanDown ^ 2)) = q11EdgeS005G017082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P02AtanDown ^ 2) 5 q11EdgeS005G017082P02AtanP5 q11EdgeS005G017082P02AtanP6 q11EdgeS005G017082P02AtanP5_exact hBridge19
def q11EdgeS005G017082P02AtanSeries : QI := ⟨((109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Rat) / (5005 * 2 ^ 507)), ((109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G017082P02AtanShifted : QI := ⟨((109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Rat) / (5005 * 2 ^ 507)), ((109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G017082P02AtanPositive : QI := ⟨((109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Rat) / (5005 * 2 ^ 507)), ((109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G017082P02AtanValue : QI := ⟨((28657675697 : Rat) / 549755813888), ((14328837849 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_bd5cb1480d0bf00c : q11EdgeS005G017082P02AtanSeries.lo = N3.frac (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a5fb3af7ecbe057 : q11EdgeS005G017082P02AtanSeries.hi = N3.frac (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanSeries_exact : atser q11EdgeS005G017082P02AtanRatio = q11EdgeS005G017082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082P02AtanRatio q11EdgeS005G017082P02AtanDown q11EdgeS005G017082P02AtanUp q11EdgeS005G017082P02AtanH0 q11EdgeS005G017082P02AtanP6 q11EdgeS005G017082P02AtanSeries
    q11EdgeS005G017082P02AtanDown_exact q11EdgeS005G017082P02AtanUp_exact q11EdgeS005G017082P02AtanH0_exact q11EdgeS005G017082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P02AtanDown = N3.frac (28683661389) (549755813888) := by simp only [q11EdgeS005G017082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P02AtanUp = N3.frac (57367322779) (1099511627776) := by simp only [q11EdgeS005G017082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P02AtanH0 = N3.frac (969985886315701615424394213911888382148046634890455176526815191456351510705798766132534424646013619305493604430551426053) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a2735bb44ca245ce
  have hBridge7 : q11EdgeS005G017082P02AtanP6 = N3.frac (310180894523264396939031341809966125872496954783561458426605978616744173155404465145183335761067262546254305621341509640351921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4d9fa5e33a0c32b9
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (28683661389 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G017082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (28683661389 : Int) * (969985886315701615424394213911888382148046634890455176526815191456351510705798766132534424646013619305493604430551426053 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (27822746715188633890793623162299439435097602142978729391577388030315192506443740206519618532932190844841131896991047271455324767617 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanH0) = N3.frac (27822746715188633890793623162299439435097602142978729391577388030315192506443740206519618532932190844841131896991047271455324767617) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28683661389 : Int) * (310180894523264396939031341809966125872496954783561458426605978616744173155404465145183335761067262546254305621341509640351921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8897123747842440544718463086135386740086854838945320656979766599165664468428405353563091527295947968129920452725879114453933672759678269 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanP6) = N3.frac (8897123747842440544718463086135386740086854838945320656979766599165664468428405353563091527295947968129920452725879114453933672759678269) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (8897123747842440544718463086135386740086854838945320656979766599165664468428405353563091527295947968129920452725879114453933672759678269 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8897123747842440544718463086135386740086854838945320656979766599165664468428405353563091527295947968129920452725879114453933672759678269 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanP6) / (13 : Rat)) = N3.frac (8897123747842440544718463086135386740086854838945320656979766599165664468428405353563091527295947968129920452725879114453933672759678269) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27822746715188633890793623162299439435097602142978729391577388030315192506443740206519618532932190844841131896991047271455324767617 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8897123747842440544718463086135386740086854838945320656979766599165664468428405353563091527295947968129920452725879114453933672759678269 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanH0) - ((q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanP6) / (13 : Rat))) = N3.frac (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27822746715188633890793623162299439435097602142978729391577388030315192506443740206519618532932190844841131896991047271455324767617 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8897123747842440544718463086135386740086854838945320656979766599165664468428405353563091527295947968129920452725879114453933672759678269 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (109315819848916368582378782286289127368459615313423583364015500523257982705618583973840880100148110832376614525957692518170239495523191848379809777203916989 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanH0) + ((q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanP6) / (13 : Rat))) = N3.frac (109315819848916368582378782286289127368459615313423583364015500523257982705618583973840880100148110832376614525957692518170239495523191848379809777203916989) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((57367322779 : Int) * 549755813888 - (28683661389 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G017082P02AtanUp - q11EdgeS005G017082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((109315819848916368582378782286289127368459615313423583364015500523257982705618583973840880100148110832376614525957692518170239495523191848379809777203916989 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanH0) + ((q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P02AtanUp - q11EdgeS005G017082P02AtanDown)) = N3.frac (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G017082P02AtanSeries.lo = N3.frac (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd5cb1480d0bf00c
  have hBridge52 : q11EdgeS005G017082P02AtanSeries.hi = N3.frac (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a5fb3af7ecbe057
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanH0) - ((q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanP6) / (13 : Rat))) = q11EdgeS005G017082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanH0) + ((q11EdgeS005G017082P02AtanDown * q11EdgeS005G017082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P02AtanUp - q11EdgeS005G017082P02AtanDown)) = q11EdgeS005G017082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_463202ae21bd9f84 : q11EdgeS005G017082P02AtanShifted.lo = N3.frac (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e686e6c115560fba : q11EdgeS005G017082P02AtanShifted.hi = N3.frac (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanShifted_exact : atanS q11EdgeS005G017082P02AtanReduced = q11EdgeS005G017082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082P02AtanReduced q11EdgeS005G017082P02AtanRatio q11EdgeS005G017082P02AtanIndex q11EdgeS005G017082P02AtanSeries q11EdgeS005G017082P02AtanShifted
    q11EdgeS005G017082P02AtanIndex_exact q11EdgeS005G017082P02AtanRatio_exact q11EdgeS005G017082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P02AtanSeries.lo = N3.frac (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd5cb1480d0bf00c
  have hBridge5 : q11EdgeS005G017082P02AtanSeries.hi = N3.frac (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a5fb3af7ecbe057
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G017082P02AtanSeries.lo) = N3.frac (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G017082P02AtanSeries.hi) = N3.frac (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G017082P02AtanShifted.lo = N3.frac (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_463202ae21bd9f84
  have hBridge17 : q11EdgeS005G017082P02AtanShifted.hi = N3.frac (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e686e6c115560fba
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G017082P02AtanSeries.lo) = q11EdgeS005G017082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G017082P02AtanSeries.hi) = q11EdgeS005G017082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G017082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cb44db8d52e4ab18 : q11EdgeS005G017082P02AtanPositive.lo = N3.frac (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9ed6c746c7f9703 : q11EdgeS005G017082P02AtanPositive.hi = N3.frac (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P02AtanPositive_exact : atanP q11EdgeS005G017082P02AtanMagnitude = q11EdgeS005G017082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082P02AtanMagnitude q11EdgeS005G017082P02AtanReduced q11EdgeS005G017082P02AtanShifted q11EdgeS005G017082P02AtanPositive
    q11EdgeS005G017082P02AtanReduced_exact q11EdgeS005G017082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P02AtanMagnitude = N3.frac (242382519842730913181) (4645543595675000000000) := by simp only [q11EdgeS005G017082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (242382519842730913181 : Int) * 1 ≤ (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P02AtanShifted.lo = N3.frac (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_463202ae21bd9f84
  have hBridge10 : q11EdgeS005G017082P02AtanShifted.hi = N3.frac (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e686e6c115560fba
  have hBridge11 : q11EdgeS005G017082P02AtanPositive.lo = N3.frac (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb44db8d52e4ab18
  have hBridge12 : q11EdgeS005G017082P02AtanPositive.hi = N3.frac (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9ed6c746c7f9703
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt15 : (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G017082P02AtanShifted.lo = q11EdgeS005G017082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G017082P02AtanShifted.hi = q11EdgeS005G017082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G017082P02AtanValue_exact : atanI q11EdgeS005G017082P02AtanArgument = q11EdgeS005G017082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082P02AtanArgument q11EdgeS005G017082P02AtanMagnitude q11EdgeS005G017082P02AtanPositive q11EdgeS005G017082P02AtanValue
    q11EdgeS005G017082P02AtanMagnitude_exact q11EdgeS005G017082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P02AtanArgument = N3.frac (242382519842730913181) (4645543595675000000000) := by simp only [q11EdgeS005G017082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4645543595675000000000 ≤ (242382519842730913181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G017082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P02AtanPositive.lo = N3.frac (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb44db8d52e4ab18
  have hBridge10 : q11EdgeS005G017082P02AtanPositive.hi = N3.frac (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9ed6c746c7f9703
  have hInt11 : 0 < ((5005 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (57315351394 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) ≤ (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180060730611889763947562342307769018565192559623809002373594875807398257772620179771129199216067912759068786148194276066048818867519910031222599813037031424 rfl
  have hInt13 : (109315819848916361731593496447609907935243038989175793497137274535361076831198302616279239410275988588796138508077757058131490896596273718850881752251649859 : Int) * 1099511627776 < ((57315351394 : Int)+1) * ((5005 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1917004228430694563657687505067864102310877000753220024360980906249708897556070527069288952731599326478075259171285807825296124366036108174461788101820809215 rfl
  have hBridge14 : (rdn q11EdgeS005G017082P02AtanPositive.lo) = N3.frac (57315351394) 1099511627776 := root129_rdn_cert (57315351394 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5005 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt16 : ((57315351396 : Int)-1) * ((5005 * 2 ^ 507 : Nat) : Int) < (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180068263129970940303192243228818976384622774925485605897307528665098453573126820949661924538894265631167104345222148106223938328956774826834576620916834303 rfl
  have hInt17 : (109315819850823638051901675489177908390812495850566128982184223742258236683026419124328297938124445310627685975622601428114409435414758879419218696632381629 : Int) * 1099511627776 ≤ (57315351396 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1916996695912613387302057604146814144491446785451543420837268253392008701755563885890756227408772973605976940974257935785121004904599243378849811293941006336 rfl
  have hBridge18 : (rup q11EdgeS005G017082P02AtanPositive.hi) = N3.frac (57315351396) 1099511627776 := root129_rup_cert (57315351396 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G017082P02AtanValue.lo = N3.frac (28657675697) (549755813888) := by simp only [q11EdgeS005G017082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G017082P02AtanValue.hi = N3.frac (14328837849) (274877906944) := by simp only [q11EdgeS005G017082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (57315351394 : Int) * 549755813888 = (28657675697 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G017082P02AtanPositive.lo) = q11EdgeS005G017082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (57315351396 : Int) * 274877906944 = (14328837849 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G017082P02AtanPositive.hi) = q11EdgeS005G017082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G017082P02 : EV := ⟨⟨((1345959663 : Rat) / 1099511627776), ((672979833 : Rat) / 549755813888)⟩, ⟨((26219355407 : Rat) / 1099511627776), ((1638709713 : Rat) / 68719476736)⟩, ⟨((28657675697 : Rat) / 549755813888), ((14328837849 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G017082P02AtU_exact : edge q11EdgeS005G017082P02U q11EdgeS005G017082Y = q11EdgeS005G017082P02 := by
  refine q11Edge082_exact q11EdgeS005G017082P02U q11EdgeS005G017082Y q11EdgeS005G017082P02LogArgument q11EdgeS005G017082P02AtanArgument q11EdgeS005G017082P02LogValue q11EdgeS005G017082P02AtanValue q11EdgeS005G017082P02
    q11EdgeS005G017082P02LogArgument_exact q11EdgeS005G017082P02AtanArgument_exact q11EdgeS005G017082P02LogValue_exact q11EdgeS005G017082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P02U = N3.frac (242382519842730913181) (4542244663422437845000) := by simp only [q11EdgeS005G017082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 4542244663422437845000 ≤ (242382519842730913181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G017082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082P02LogValue.lo = N3.frac (26219355407) (549755813888) := by simp only [q11EdgeS005G017082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082P02LogValue.hi = N3.frac (1638709713) (34359738368) := by simp only [q11EdgeS005G017082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (26219355407 : Int) * (1099511627776 : Int) = (26219355407 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.lo) = N3.frac (26219355407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1638709713 : Int) * (68719476736 : Int) = (1638709713 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.hi) = N3.frac (1638709713) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082P02AtanValue.lo = N3.frac (28657675697) (549755813888) := by simp only [q11EdgeS005G017082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082P02AtanValue.hi = N3.frac (14328837849) (274877906944) := by simp only [q11EdgeS005G017082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((26219355407 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1073292272369 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1073292272369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (242382519842730913181 : Int) * (-1073292272369 : Int) * (4994250823636453882078135582720000 : Int) = (-260147285504528894314637944195789 : Int) * 4542244663422437845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.lo) - (1 : Rat))) = N3.frac (-260147285504528894314637944195789) (4994250823636453882078135582720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (28657675697 : Int) * (7803516911931959190747086848 : Int) = (416032755628529505657734375 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082P02AtanValue.lo) = N3.frac (416032755628529505657734375) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-260147285504528894314637944195789 : Int) * 7803516911931959190747086848 + (416032755628529505657734375 : Int) * 4994250823636453882078135582720000) * (4994250823636453882078135582720000 : Int) = (6113678097729989306312055804211 : Int) * 4994250823636453882078135582720000 * 7803516911931959190747086848 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P02AtanValue.lo)) = N3.frac (6113678097729989306312055804211) (4994250823636453882078135582720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1638709713 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-67080767023 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.hi) - (1 : Rat)) = N3.frac (-67080767023) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (312140676477278367629883473920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (242382519842730913181 : Int) * (-67080767023 : Int) * (312140676477278367629883473920000 : Int) = (-16259205344017906987174700830163 : Int) * 4542244663422437845000 * 68719476736 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.hi) - (1 : Rat))) = N3.frac (-16259205344017906987174700830163) (312140676477278367629883473920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (14328837849 : Int) * (3901758455965979595373543424 : Int) = (208016377821523414697109375 : Int) * 908448932684487569 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082P02AtanValue.hi) = N3.frac (208016377821523414697109375) (3901758455965979595373543424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (312140676477278367629883473920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (312140676477278367629883473920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-16259205344017906987174700830163 : Int) * 3901758455965979595373543424 + (208016377821523414697109375 : Int) * 312140676477278367629883473920000) * (312140676477278367629883473920000 : Int) = (382104881703966188594049169837 : Int) * 312140676477278367629883473920000 * 3901758455965979595373543424 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P02AtanValue.hi)) = N3.frac (382104881703966188594049169837) (312140676477278367629883473920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4994250823636453882078135582720000 : Nat) := by decide +kernel
  have hInt79 : (1345959663 : Int) * 4994250823636453882078135582720000 ≤ (6113678097729989306312055804211 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (6113678097729989306312055804211 : Int) * 1099511627776 < ((1345959663 : Int)+1) * 4994250823636453882078135582720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P02AtanValue.lo))) = N3.frac (1345959663) 1099511627776 := root129_rdn_cert (1345959663 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (312140676477278367629883473920000 : Nat) := by decide +kernel
  have hInt83 : ((1345959666 : Int)-1) * 312140676477278367629883473920000 < (382104881703966188594049169837 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (382104881703966188594049169837 : Int) * 1099511627776 ≤ (1345959666 : Int) * 312140676477278367629883473920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P02AtanValue.hi))) = N3.frac (1345959666) 1099511627776 := root129_rup_cert (1345959666 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082P02.g.lo = N3.frac (1345959663) (1099511627776) := by simp only [q11EdgeS005G017082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1345959663 : Int) * 1099511627776 = (1345959663 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P02AtanValue.lo))) = q11EdgeS005G017082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082P02.g.hi = N3.frac (672979833) (549755813888) := by simp only [q11EdgeS005G017082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1345959666 : Int) * 549755813888 = (672979833 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P02AtanValue.hi))) = q11EdgeS005G017082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082P02.l.lo = N3.frac (26219355407) (1099511627776) := by simp only [q11EdgeS005G017082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (26219355407 : Int) * 1099511627776 = (26219355407 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.lo) = q11EdgeS005G017082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082P02.l.hi = N3.frac (1638709713) (68719476736) := by simp only [q11EdgeS005G017082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1638709713 : Int) * 68719476736 = (1638709713 : Int) * 68719476736 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P02LogValue.hi) = q11EdgeS005G017082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082P02.a.lo = N3.frac (28657675697) (549755813888) := by simp only [q11EdgeS005G017082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (28657675697 : Int) * 549755813888 = (28657675697 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082P02AtanValue.lo = q11EdgeS005G017082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082P02.a.hi = N3.frac (14328837849) (274877906944) := by simp only [q11EdgeS005G017082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (14328837849 : Int) * 274877906944 = (14328837849 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082P02AtanValue.hi = q11EdgeS005G017082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082P02_exact : edge (q11EdgeS005G017082X - pinnedEdge 2) q11EdgeS005G017082Y = q11EdgeS005G017082P02 := by
  rw [q11EdgeS005G017082P02U_exact]
  exact q11EdgeS005G017082P02AtU_exact

end Li2Lean.P0.Q11Data
end
