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

def q11EdgeS005G017082P08U : Rat := ((-3164300977724097470569 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082P08LogArgument : Rat := ((31593875976942687075359373038710423821183761 : Rat) / 20631986582389615662979396202888244025000000)
def q11EdgeS005G017082P08AtanArgument : Rat := ((-3164300977724097470569 : Rat) / 4645543595675000000000)
theorem q11EdgeS005G017082P08U_exact : q11EdgeS005G017082X - pinnedEdge 8 = q11EdgeS005G017082P08U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 32 - (40 : Int) * 4542244663422437845000) * (4542244663422437845000 : Int) = (-3164300977724097470569 : Int) * 4542244663422437845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X - pinnedEdge 8) = N3.frac (-3164300977724097470569) (4542244663422437845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082P08U = N3.frac (-3164300977724097470569) (4542244663422437845000) := by simp only [q11EdgeS005G017082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3164300977724097470569 : Int) * 4542244663422437845000 = (-3164300977724097470569 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X - pinnedEdge 8) = q11EdgeS005G017082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082P08LogArgument_exact : q11EdgeS005G017082P08U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082P08LogArgument := by
  have hBridge1 : q11EdgeS005G017082P08U = N3.frac (-3164300977724097470569) (4542244663422437845000) := by simp only [q11EdgeS005G017082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3164300977724097470569 : Int) * (-3164300977724097470569 : Int) * (20631986582389615662979396202888244025000000 : Int) = (10012800677625679196653748038710423821183761 : Int) * 4542244663422437845000 * 4542244663422437845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P08U * q11EdgeS005G017082P08U) = N3.frac (10012800677625679196653748038710423821183761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08U ^ 2) = (q11EdgeS005G017082P08U * q11EdgeS005G017082P08U) := pow_two q11EdgeS005G017082P08U
  have hBridge8 : (q11EdgeS005G017082P08U ^ 2) = N3.frac (10012800677625679196653748038710423821183761) (20631986582389615662979396202888244025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10012800677625679196653748038710423821183761 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 20631986582389615662979396202888244025000000) * (20631986582389615662979396202888244025000000 : Int) = (31593875976942687075359373038710423821183761 : Int) * 20631986582389615662979396202888244025000000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082P08U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (31593875976942687075359373038710423821183761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082P08LogArgument = N3.frac (31593875976942687075359373038710423821183761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31593875976942687075359373038710423821183761 : Int) * 20631986582389615662979396202888244025000000 = (31593875976942687075359373038710423821183761 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082P08U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082P08AtanArgument_exact : q11EdgeS005G017082P08U / q11EdgeS005G017082Y = q11EdgeS005G017082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G017082P08U = N3.frac (-3164300977724097470569) (4542244663422437845000) := by simp only [q11EdgeS005G017082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3164300977724097470569 : Int) * 908448932684487569 * (4645543595675000000000 : Int) = (-3164300977724097470569 : Int) * 4542244663422437845000 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P08U / q11EdgeS005G017082Y) = N3.frac (-3164300977724097470569) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082P08AtanArgument = N3.frac (-3164300977724097470569) (4645543595675000000000) := by simp only [q11EdgeS005G017082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3164300977724097470569 : Int) * 4645543595675000000000 = (-3164300977724097470569 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P08U / q11EdgeS005G017082Y) = q11EdgeS005G017082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082P08LogK : Int := 1
def q11EdgeS005G017082P08LogDown : Rat := ((420922070015 : Rat) / 549755813888)
def q11EdgeS005G017082P08LogUp : Rat := ((841844140031 : Rat) / 1099511627776)
def q11EdgeS005G017082P08LogY : Rat := ((-128833743873 : Rat) / 970677883903)
theorem q11EdgeS005G017082P08LogK_exact : logRed q11EdgeS005G017082P08LogArgument = q11EdgeS005G017082P08LogK := by
  have hBridge1 : q11EdgeS005G017082P08LogArgument = N3.frac (31593875976942687075359373038710423821183761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20631986582389615662979396202888244025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1499572459289453026748025472382935637337841 : Int) * 31593875976942687075359373038710423821183761 + (-2296303659758518144382008373726816044569412 : Int) * 20631986582389615662979396202888244025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082P08LogArgument.num = (31593875976942687075359373038710423821183761 : Int) ∧ q11EdgeS005G017082P08LogArgument.den = (20631986582389615662979396202888244025000000 : Nat) := N3.canonical hInt2 (1499572459289453026748025472382935637337841) (-2296303659758518144382008373726816044569412) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 31593875976942687075359373038710423821183761 := by decide +kernel
  have hInt6 : (31593875976942687075359373038710423821183761 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 31593875976942687075359373038710423821183761 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (31593875976942687075359373038710423821183761 : Int) * 1 * (41263973164779231325958792405776488050000000 : Int) = (31593875976942687075359373038710423821183761 : Int) * 20631986582389615662979396202888244025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P08LogArgument / pow2z (1 : Int)) = N3.frac (31593875976942687075359373038710423821183761) (41263973164779231325958792405776488050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (31593875976942687075359373038710423821183761 : Int) * 3 ≤ (4 : Int) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (41263973164779231325958792405776488050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 41263973164779231325958792405776488050000000 ≤ (31593875976942687075359373038710423821183761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G017082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 31593875976942687075359373038710423821183761 : Int) - (Nat.log2 20631986582389615662979396202888244025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G017082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G017082P08LogDown_exact : rdn (q11EdgeS005G017082P08LogArgument / pow2z q11EdgeS005G017082P08LogK) = q11EdgeS005G017082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G017082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P08LogArgument = N3.frac (31593875976942687075359373038710423821183761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41263973164779231325958792405776488050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31593875976942687075359373038710423821183761 : Int) * 1 * (41263973164779231325958792405776488050000000 : Int) = (31593875976942687075359373038710423821183761 : Int) * 20631986582389615662979396202888244025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P08LogArgument / pow2z q11EdgeS005G017082P08LogK) = N3.frac (31593875976942687075359373038710423821183761) (41263973164779231325958792405776488050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (41263973164779231325958792405776488050000000 : Nat) := by decide +kernel
  have hInt17 : (841844140030 : Int) * 41263973164779231325958792405776488050000000 ≤ (31593875976942687075359373038710423821183761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (31593875976942687075359373038710423821183761 : Int) * 1099511627776 < ((841844140030 : Int)+1) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082P08LogArgument / pow2z q11EdgeS005G017082P08LogK)) = N3.frac (841844140030) 1099511627776 := root129_rdn_cert (841844140030 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P08LogDown = N3.frac (420922070015) (549755813888) := by simp only [q11EdgeS005G017082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (841844140030 : Int) * 549755813888 = (420922070015 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082P08LogArgument / pow2z q11EdgeS005G017082P08LogK)) = q11EdgeS005G017082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P08LogUp_exact : rup (q11EdgeS005G017082P08LogArgument / pow2z q11EdgeS005G017082P08LogK) = q11EdgeS005G017082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G017082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P08LogArgument = N3.frac (31593875976942687075359373038710423821183761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41263973164779231325958792405776488050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31593875976942687075359373038710423821183761 : Int) * 1 * (41263973164779231325958792405776488050000000 : Int) = (31593875976942687075359373038710423821183761 : Int) * 20631986582389615662979396202888244025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P08LogArgument / pow2z q11EdgeS005G017082P08LogK) = N3.frac (31593875976942687075359373038710423821183761) (41263973164779231325958792405776488050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (41263973164779231325958792405776488050000000 : Nat) := by decide +kernel
  have hInt17 : ((841844140031 : Int)-1) * 41263973164779231325958792405776488050000000 < (31593875976942687075359373038710423821183761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (31593875976942687075359373038710423821183761 : Int) * 1099511627776 ≤ (841844140031 : Int) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082P08LogArgument / pow2z q11EdgeS005G017082P08LogK)) = N3.frac (841844140031) 1099511627776 := root129_rup_cert (841844140031 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P08LogUp = N3.frac (841844140031) (1099511627776) := by simp only [q11EdgeS005G017082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (841844140031 : Int) * 1099511627776 = (841844140031 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082P08LogArgument / pow2z q11EdgeS005G017082P08LogK)) = q11EdgeS005G017082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P08LogY_exact : logCoordinate q11EdgeS005G017082P08LogDown = q11EdgeS005G017082P08LogY := by
  have hBridge1 : q11EdgeS005G017082P08LogDown = N3.frac (420922070015) (549755813888) := by simp only [q11EdgeS005G017082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((420922070015 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-128833743873 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082P08LogDown - (1 : Rat)) = N3.frac (-128833743873) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((420922070015 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (970677883903 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P08LogDown + (1 : Rat)) = N3.frac (970677883903) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-128833743873 : Int) * 549755813888 * (970677883903 : Int) = (-128833743873 : Int) * 549755813888 * (970677883903 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082P08LogDown - (1 : Rat)) / (q11EdgeS005G017082P08LogDown + (1 : Rat))) = N3.frac (-128833743873) (970677883903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082P08LogDown = ((q11EdgeS005G017082P08LogDown - (1 : Rat)) / (q11EdgeS005G017082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082P08LogDown = N3.frac (-128833743873) (970677883903) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-128833743873 : Int) * 970677883903 = (-128833743873 : Int) * 970677883903 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082P08LogDown = q11EdgeS005G017082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082P08LogH0 : Rat := ((41085057920054802593859422409064765812599397986790078256851052265941352641860545275736622468600036074207177043792787090324 : Rat) / 40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695)
def q11EdgeS005G017082P08LogH1 : Rat := ((43811483643377662841445290571386613853756912582156866600353757254934524160418552472452122092372503 : Rat) / 130042413696314142609326997170509411724451669263351727433630738852856716777228648154285584134758565)
def q11EdgeS005G017082P08LogH2 : Rat := ((9318566042104997650296607221199618331983923960276795534188637000889606304 : Rat) / 46005896457931197690016216302733810016073861722710269082187712234518231095)
def q11EdgeS005G017082P08LogH3 : Rat := ((1414457235110929308779175676307794570622066459473 : Rat) / 9765471658380376009622079844059090642157584814091)
def q11EdgeS005G017082P08LogH4 : Rat := ((10513754299325469297008660 : Rat) / 93279339875542188704827491)
def q11EdgeS005G017082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P08LogP1 : Rat := ((16598133560333765040129 : Rat) / 942215554298405946513409)
def q11EdgeS005G017082P08LogP2 : Rat := ((275498037686678027027551202360492312980336641 : Rat) / 887770150761852364511098167641735512923416801281)
def q11EdgeS005G017082P08LogP3 : Rat := ((4572753225133346938924539502537591851845401137445850046571294066689 : Rat) / 836470844689658139818476660049705636655888394958368528767049313354876929)
def q11EdgeS005G017082P08LogP4 : Rat := ((75899168769210266465773315137061136716865005592864340074066275366297953465867913687162881 : Rat) / 788135840583722076420163619215208555905767692505161984446246902138525556225628170632033843240961)
def q11EdgeS005G017082P08LogP5 : Rat := ((1259784540349665307632107861455498066643683840751940103413390506722425187610978533310787535155995787329124251649 : Rat) / 742593847898031801106781613442994160527790748479068351652024165212536943957067713220791328753976234459750536578604546049)
def q11EdgeS005G017082P08LogP6 : Rat := ((20910072057967425915039913489857882516821196003775483719028627657165265803427236905192539101113846077786093938938012346022055579422721 : Rat) / 699683474015830189046490707070038213729751923395205490908035737106390961584396960086902180350084968356728277333936989251969202303937188736471041)
theorem q11EdgeS005G017082P08LogH6_exact : hsum (q11EdgeS005G017082P08LogY ^ 2) 6 0 = q11EdgeS005G017082P08LogH6 := by
  have hBridge1 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge8 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082P08LogH5_exact : hsum (q11EdgeS005G017082P08LogY ^ 2) 5 1 = q11EdgeS005G017082P08LogH5 := by
  have hBridge1 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge8 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16598133560333765040129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 942215554298405946513409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH6)) = q11EdgeS005G017082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P08LogY ^ 2) 5 0 q11EdgeS005G017082P08LogH6 q11EdgeS005G017082P08LogH5 q11EdgeS005G017082P08LogH6_exact hBridge32
theorem q11EdgeS005G017082P08LogH4_exact : hsum (q11EdgeS005G017082P08LogY ^ 2) 4 2 = q11EdgeS005G017082P08LogH4 := by
  have hBridge1 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge8 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P08LogH4 = N3.frac (10513754299325469297008660) (93279339875542188704827491) := by simp only [q11EdgeS005G017082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10364371097282465411647499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16598133560333765040129 : Int) * (1 : Int) * (10364371097282465411647499 : Int) = (16598133560333765040129 : Int) * 942215554298405946513409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH5) = N3.frac (16598133560333765040129) (10364371097282465411647499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10364371097282465411647499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (93279339875542188704827491 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10364371097282465411647499 + (16598133560333765040129 : Int) * 9) * (93279339875542188704827491 : Int) = (10513754299325469297008660 : Int) * 9 * 10364371097282465411647499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH5)) = N3.frac (10513754299325469297008660) (93279339875542188704827491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93279339875542188704827491 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (93279339875542188704827491 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10513754299325469297008660 : Int) * 93279339875542188704827491 = (10513754299325469297008660 : Int) * 93279339875542188704827491 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH5)) = q11EdgeS005G017082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P08LogY ^ 2) 4 1 q11EdgeS005G017082P08LogH5 q11EdgeS005G017082P08LogH4 q11EdgeS005G017082P08LogH5_exact hBridge32
theorem q11EdgeS005G017082P08LogH3_exact : hsum (q11EdgeS005G017082P08LogY ^ 2) 3 3 = q11EdgeS005G017082P08LogH3 := by
  have hBridge1 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge8 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P08LogH3 = N3.frac (1414457235110929308779175676307794570622066459473) (9765471658380376009622079844059090642157584814091) := by simp only [q11EdgeS005G017082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P08LogH4 = N3.frac (10513754299325469297008660) (93279339875542188704827491) := by simp only [q11EdgeS005G017082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93279339875542188704827491 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9765471658380376009622079844059090642157584814091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16598133560333765040129 : Int) * (10513754299325469297008660 : Int) * (9765471658380376009622079844059090642157584814091 : Int) = (19389855342304164547449984299353050313840057460 : Int) * 942215554298405946513409 * 93279339875542188704827491 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH4) = N3.frac (19389855342304164547449984299353050313840057460) (9765471658380376009622079844059090642157584814091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9765471658380376009622079844059090642157584814091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9765471658380376009622079844059090642157584814091 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9765471658380376009622079844059090642157584814091 + (19389855342304164547449984299353050313840057460 : Int) * 7) * (9765471658380376009622079844059090642157584814091 : Int) = (1414457235110929308779175676307794570622066459473 : Int) * 7 * 9765471658380376009622079844059090642157584814091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH4)) = N3.frac (1414457235110929308779175676307794570622066459473) (9765471658380376009622079844059090642157584814091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9765471658380376009622079844059090642157584814091 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9765471658380376009622079844059090642157584814091 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1414457235110929308779175676307794570622066459473 : Int) * 9765471658380376009622079844059090642157584814091 = (1414457235110929308779175676307794570622066459473 : Int) * 9765471658380376009622079844059090642157584814091 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH4)) = q11EdgeS005G017082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P08LogY ^ 2) 3 2 q11EdgeS005G017082P08LogH4 q11EdgeS005G017082P08LogH3 q11EdgeS005G017082P08LogH4_exact hBridge32
theorem q11EdgeS005G017082P08LogH2_exact : hsum (q11EdgeS005G017082P08LogY ^ 2) 2 4 = q11EdgeS005G017082P08LogH2 := by
  have hBridge1 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge8 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P08LogH2 = N3.frac (9318566042104997650296607221199618331983923960276795534188637000889606304) (46005896457931197690016216302733810016073861722710269082187712234518231095) := by simp only [q11EdgeS005G017082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P08LogH3 = N3.frac (1414457235110929308779175676307794570622066459473) (9765471658380376009622079844059090642157584814091) := by simp only [q11EdgeS005G017082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9765471658380376009622079844059090642157584814091 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9201179291586239538003243260546762003214772344542053816437542446903646219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16598133560333765040129 : Int) * (1414457235110929308779175676307794570622066459473 : Int) * (9201179291586239538003243260546762003214772344542053816437542446903646219 : Int) = (23477350103751622458672792130571265753830323146948343550218910797192017 : Int) * 942215554298405946513409 * 9765471658380376009622079844059090642157584814091 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH3) = N3.frac (23477350103751622458672792130571265753830323146948343550218910797192017) (9201179291586239538003243260546762003214772344542053816437542446903646219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9201179291586239538003243260546762003214772344542053816437542446903646219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (46005896457931197690016216302733810016073861722710269082187712234518231095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9201179291586239538003243260546762003214772344542053816437542446903646219 + (23477350103751622458672792130571265753830323146948343550218910797192017 : Int) * 5) * (46005896457931197690016216302733810016073861722710269082187712234518231095 : Int) = (9318566042104997650296607221199618331983923960276795534188637000889606304 : Int) * 5 * 9201179291586239538003243260546762003214772344542053816437542446903646219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH3)) = N3.frac (9318566042104997650296607221199618331983923960276795534188637000889606304) (46005896457931197690016216302733810016073861722710269082187712234518231095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46005896457931197690016216302733810016073861722710269082187712234518231095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46005896457931197690016216302733810016073861722710269082187712234518231095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9318566042104997650296607221199618331983923960276795534188637000889606304 : Int) * 46005896457931197690016216302733810016073861722710269082187712234518231095 = (9318566042104997650296607221199618331983923960276795534188637000889606304 : Int) * 46005896457931197690016216302733810016073861722710269082187712234518231095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH3)) = q11EdgeS005G017082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P08LogY ^ 2) 2 3 q11EdgeS005G017082P08LogH3 q11EdgeS005G017082P08LogH2 q11EdgeS005G017082P08LogH3_exact hBridge32
theorem q11EdgeS005G017082P08LogH1_exact : hsum (q11EdgeS005G017082P08LogY ^ 2) 1 5 = q11EdgeS005G017082P08LogH1 := by
  have hBridge1 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge8 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P08LogH1 = N3.frac (43811483643377662841445290571386613853756912582156866600353757254934524160418552472452122092372503) (130042413696314142609326997170509411724451669263351727433630738852856716777228648154285584134758565) := by simp only [q11EdgeS005G017082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P08LogH2 = N3.frac (9318566042104997650296607221199618331983923960276795534188637000889606304) (46005896457931197690016216302733810016073861722710269082187712234518231095) := by simp only [q11EdgeS005G017082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46005896457931197690016216302733810016073861722710269082187712234518231095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43347471232104714203108999056836470574817223087783909144543579617618905592409549384761861378252855 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16598133560333765040129 : Int) * (9318566042104997650296607221199618331983923960276795534188637000889606304 : Int) * (43347471232104714203108999056836470574817223087783909144543579617618905592409549384761861378252855 : Int) = (154670803757649546112097171516714426313229831457652485270059212438539522669667695896753571373216 : Int) * 942215554298405946513409 * 46005896457931197690016216302733810016073861722710269082187712234518231095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH2) = N3.frac (154670803757649546112097171516714426313229831457652485270059212438539522669667695896753571373216) (43347471232104714203108999056836470574817223087783909144543579617618905592409549384761861378252855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43347471232104714203108999056836470574817223087783909144543579617618905592409549384761861378252855 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (130042413696314142609326997170509411724451669263351727433630738852856716777228648154285584134758565 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43347471232104714203108999056836470574817223087783909144543579617618905592409549384761861378252855 + (154670803757649546112097171516714426313229831457652485270059212438539522669667695896753571373216 : Int) * 3) * (130042413696314142609326997170509411724451669263351727433630738852856716777228648154285584134758565 : Int) = (43811483643377662841445290571386613853756912582156866600353757254934524160418552472452122092372503 : Int) * 3 * 43347471232104714203108999056836470574817223087783909144543579617618905592409549384761861378252855 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH2)) = N3.frac (43811483643377662841445290571386613853756912582156866600353757254934524160418552472452122092372503) (130042413696314142609326997170509411724451669263351727433630738852856716777228648154285584134758565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130042413696314142609326997170509411724451669263351727433630738852856716777228648154285584134758565 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (130042413696314142609326997170509411724451669263351727433630738852856716777228648154285584134758565 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43811483643377662841445290571386613853756912582156866600353757254934524160418552472452122092372503 : Int) * 130042413696314142609326997170509411724451669263351727433630738852856716777228648154285584134758565 = (43811483643377662841445290571386613853756912582156866600353757254934524160418552472452122092372503 : Int) * 130042413696314142609326997170509411724451669263351727433630738852856716777228648154285584134758565 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH2)) = q11EdgeS005G017082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P08LogY ^ 2) 1 4 q11EdgeS005G017082P08LogH2 q11EdgeS005G017082P08LogH1 q11EdgeS005G017082P08LogH2_exact hBridge32
theorem q11EdgeS005G017082P08LogH0_exact : hsum (q11EdgeS005G017082P08LogY ^ 2) 0 6 = q11EdgeS005G017082P08LogH0 := by
  have hBridge1 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge8 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P08LogH0 = N3.frac (41085057920054802593859422409064765812599397986790078256851052265941352641860545275736622468600036074207177043792787090324) (40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695) := by simp only [q11EdgeS005G017082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P08LogH1 = N3.frac (43811483643377662841445290571386613853756912582156866600353757254934524160418552472452122092372503) (130042413696314142609326997170509411724451669263351727433630738852856716777228648154285584134758565) := by simp only [q11EdgeS005G017082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (130042413696314142609326997170509411724451669263351727433630738852856716777228648154285584134758565 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16598133560333765040129 : Int) * (43811483643377662841445290571386613853756912582156866600353757254934524160418552472452122092372503 : Int) * (40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 : Int) = (242396285663053532986433669700086983570906820441318915989723179251820724221821048593099387131343178920897531969537057629 : Int) * 942215554298405946513409 * 130042413696314142609326997170509411724451669263351727433630738852856716777228648154285584134758565 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH1) = N3.frac (242396285663053532986433669700086983570906820441318915989723179251820724221821048593099387131343178920897531969537057629) (40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 + (242396285663053532986433669700086983570906820441318915989723179251820724221821048593099387131343178920897531969537057629 : Int) * 1) * (40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 : Int) = (41085057920054802593859422409064765812599397986790078256851052265941352641860545275736622468600036074207177043792787090324 : Int) * 1 * 40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH1)) = N3.frac (41085057920054802593859422409064765812599397986790078256851052265941352641860545275736622468600036074207177043792787090324) (40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41085057920054802593859422409064765812599397986790078256851052265941352641860545275736622468600036074207177043792787090324 : Int) * 40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 = (41085057920054802593859422409064765812599397986790078256851052265941352641860545275736622468600036074207177043792787090324 : Int) * 40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P08LogY ^ 2) * q11EdgeS005G017082P08LogH1)) = q11EdgeS005G017082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P08LogY ^ 2) 0 5 q11EdgeS005G017082P08LogH1 q11EdgeS005G017082P08LogH0 q11EdgeS005G017082P08LogH1_exact hBridge32
theorem q11EdgeS005G017082P08LogP0_exact : (q11EdgeS005G017082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P08LogP0 := by
  have hBridge1 : q11EdgeS005G017082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082P08LogP1_exact : (q11EdgeS005G017082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P08LogP1 := by
  have hBridge1 : q11EdgeS005G017082P08LogP1 = N3.frac (16598133560333765040129) (942215554298405946513409) := by simp only [q11EdgeS005G017082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge10 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (16598133560333765040129 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 1 * 942215554298405946513409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P08LogP0 * (q11EdgeS005G017082P08LogY ^ 2)) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16598133560333765040129 : Int) * 942215554298405946513409 = (16598133560333765040129 : Int) * 942215554298405946513409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P08LogP0 * (q11EdgeS005G017082P08LogY ^ 2)) = q11EdgeS005G017082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P08LogY ^ 2) 0 q11EdgeS005G017082P08LogP0 q11EdgeS005G017082P08LogP1 q11EdgeS005G017082P08LogP0_exact hBridge19
theorem q11EdgeS005G017082P08LogP2_exact : (q11EdgeS005G017082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P08LogP2 := by
  have hBridge1 : q11EdgeS005G017082P08LogP2 = N3.frac (275498037686678027027551202360492312980336641) (887770150761852364511098167641735512923416801281) := by simp only [q11EdgeS005G017082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P08LogP1 = N3.frac (16598133560333765040129) (942215554298405946513409) := by simp only [q11EdgeS005G017082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge10 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge9.trans hBridge8
  have hInt11 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (887770150761852364511098167641735512923416801281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16598133560333765040129 : Int) * (16598133560333765040129 : Int) * (887770150761852364511098167641735512923416801281 : Int) = (275498037686678027027551202360492312980336641 : Int) * 942215554298405946513409 * 942215554298405946513409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P08LogP1 * (q11EdgeS005G017082P08LogY ^ 2)) = N3.frac (275498037686678027027551202360492312980336641) (887770150761852364511098167641735512923416801281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (887770150761852364511098167641735512923416801281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (887770150761852364511098167641735512923416801281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (275498037686678027027551202360492312980336641 : Int) * 887770150761852364511098167641735512923416801281 = (275498037686678027027551202360492312980336641 : Int) * 887770150761852364511098167641735512923416801281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P08LogP1 * (q11EdgeS005G017082P08LogY ^ 2)) = q11EdgeS005G017082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P08LogY ^ 2) 1 q11EdgeS005G017082P08LogP1 q11EdgeS005G017082P08LogP2 q11EdgeS005G017082P08LogP1_exact hBridge19
theorem q11EdgeS005G017082P08LogP3_exact : (q11EdgeS005G017082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P08LogP3 := by
  have hBridge1 : q11EdgeS005G017082P08LogP3 = N3.frac (4572753225133346938924539502537591851845401137445850046571294066689) (836470844689658139818476660049705636655888394958368528767049313354876929) := by simp only [q11EdgeS005G017082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P08LogP2 = N3.frac (275498037686678027027551202360492312980336641) (887770150761852364511098167641735512923416801281) := by simp only [q11EdgeS005G017082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge10 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge9.trans hBridge8
  have hInt11 : (887770150761852364511098167641735512923416801281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (836470844689658139818476660049705636655888394958368528767049313354876929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (275498037686678027027551202360492312980336641 : Int) * (16598133560333765040129 : Int) * (836470844689658139818476660049705636655888394958368528767049313354876929 : Int) = (4572753225133346938924539502537591851845401137445850046571294066689 : Int) * 887770150761852364511098167641735512923416801281 * 942215554298405946513409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P08LogP2 * (q11EdgeS005G017082P08LogY ^ 2)) = N3.frac (4572753225133346938924539502537591851845401137445850046571294066689) (836470844689658139818476660049705636655888394958368528767049313354876929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (836470844689658139818476660049705636655888394958368528767049313354876929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (836470844689658139818476660049705636655888394958368528767049313354876929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4572753225133346938924539502537591851845401137445850046571294066689 : Int) * 836470844689658139818476660049705636655888394958368528767049313354876929 = (4572753225133346938924539502537591851845401137445850046571294066689 : Int) * 836470844689658139818476660049705636655888394958368528767049313354876929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P08LogP2 * (q11EdgeS005G017082P08LogY ^ 2)) = q11EdgeS005G017082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P08LogY ^ 2) 2 q11EdgeS005G017082P08LogP2 q11EdgeS005G017082P08LogP3 q11EdgeS005G017082P08LogP2_exact hBridge19
theorem q11EdgeS005G017082P08LogP4_exact : (q11EdgeS005G017082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P08LogP4 := by
  have hBridge1 : q11EdgeS005G017082P08LogP4 = N3.frac (75899168769210266465773315137061136716865005592864340074066275366297953465867913687162881) (788135840583722076420163619215208555905767692505161984446246902138525556225628170632033843240961) := by simp only [q11EdgeS005G017082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P08LogP3 = N3.frac (4572753225133346938924539502537591851845401137445850046571294066689) (836470844689658139818476660049705636655888394958368528767049313354876929) := by simp only [q11EdgeS005G017082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge10 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge9.trans hBridge8
  have hInt11 : (836470844689658139818476660049705636655888394958368528767049313354876929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (788135840583722076420163619215208555905767692505161984446246902138525556225628170632033843240961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4572753225133346938924539502537591851845401137445850046571294066689 : Int) * (16598133560333765040129 : Int) * (788135840583722076420163619215208555905767692505161984446246902138525556225628170632033843240961 : Int) = (75899168769210266465773315137061136716865005592864340074066275366297953465867913687162881 : Int) * 836470844689658139818476660049705636655888394958368528767049313354876929 * 942215554298405946513409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P08LogP3 * (q11EdgeS005G017082P08LogY ^ 2)) = N3.frac (75899168769210266465773315137061136716865005592864340074066275366297953465867913687162881) (788135840583722076420163619215208555905767692505161984446246902138525556225628170632033843240961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (788135840583722076420163619215208555905767692505161984446246902138525556225628170632033843240961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (788135840583722076420163619215208555905767692505161984446246902138525556225628170632033843240961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75899168769210266465773315137061136716865005592864340074066275366297953465867913687162881 : Int) * 788135840583722076420163619215208555905767692505161984446246902138525556225628170632033843240961 = (75899168769210266465773315137061136716865005592864340074066275366297953465867913687162881 : Int) * 788135840583722076420163619215208555905767692505161984446246902138525556225628170632033843240961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P08LogP3 * (q11EdgeS005G017082P08LogY ^ 2)) = q11EdgeS005G017082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P08LogY ^ 2) 3 q11EdgeS005G017082P08LogP3 q11EdgeS005G017082P08LogP4 q11EdgeS005G017082P08LogP3_exact hBridge19
theorem q11EdgeS005G017082P08LogP5_exact : (q11EdgeS005G017082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P08LogP5 := by
  have hBridge1 : q11EdgeS005G017082P08LogP5 = N3.frac (1259784540349665307632107861455498066643683840751940103413390506722425187610978533310787535155995787329124251649) (742593847898031801106781613442994160527790748479068351652024165212536943957067713220791328753976234459750536578604546049) := by simp only [q11EdgeS005G017082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P08LogP4 = N3.frac (75899168769210266465773315137061136716865005592864340074066275366297953465867913687162881) (788135840583722076420163619215208555905767692505161984446246902138525556225628170632033843240961) := by simp only [q11EdgeS005G017082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge10 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge9.trans hBridge8
  have hInt11 : (788135840583722076420163619215208555905767692505161984446246902138525556225628170632033843240961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (742593847898031801106781613442994160527790748479068351652024165212536943957067713220791328753976234459750536578604546049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75899168769210266465773315137061136716865005592864340074066275366297953465867913687162881 : Int) * (16598133560333765040129 : Int) * (742593847898031801106781613442994160527790748479068351652024165212536943957067713220791328753976234459750536578604546049 : Int) = (1259784540349665307632107861455498066643683840751940103413390506722425187610978533310787535155995787329124251649 : Int) * 788135840583722076420163619215208555905767692505161984446246902138525556225628170632033843240961 * 942215554298405946513409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P08LogP4 * (q11EdgeS005G017082P08LogY ^ 2)) = N3.frac (1259784540349665307632107861455498066643683840751940103413390506722425187610978533310787535155995787329124251649) (742593847898031801106781613442994160527790748479068351652024165212536943957067713220791328753976234459750536578604546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (742593847898031801106781613442994160527790748479068351652024165212536943957067713220791328753976234459750536578604546049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (742593847898031801106781613442994160527790748479068351652024165212536943957067713220791328753976234459750536578604546049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1259784540349665307632107861455498066643683840751940103413390506722425187610978533310787535155995787329124251649 : Int) * 742593847898031801106781613442994160527790748479068351652024165212536943957067713220791328753976234459750536578604546049 = (1259784540349665307632107861455498066643683840751940103413390506722425187610978533310787535155995787329124251649 : Int) * 742593847898031801106781613442994160527790748479068351652024165212536943957067713220791328753976234459750536578604546049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P08LogP4 * (q11EdgeS005G017082P08LogY ^ 2)) = q11EdgeS005G017082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P08LogY ^ 2) 4 q11EdgeS005G017082P08LogP4 q11EdgeS005G017082P08LogP5 q11EdgeS005G017082P08LogP4_exact hBridge19
theorem q11EdgeS005G017082P08LogP6_exact : (q11EdgeS005G017082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P08LogP6 := by
  have hBridge1 : q11EdgeS005G017082P08LogP6 = N3.frac (20910072057967425915039913489857882516821196003775483719028627657165265803427236905192539101113846077786093938938012346022055579422721) (699683474015830189046490707070038213729751923395205490908035737106390961584396960086902180350084968356728277333936989251969202303937188736471041) := by simp only [q11EdgeS005G017082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P08LogP5 = N3.frac (1259784540349665307632107861455498066643683840751940103413390506722425187610978533310787535155995787329124251649) (742593847898031801106781613442994160527790748479068351652024165212536943957067713220791328753976234459750536578604546049) := by simp only [q11EdgeS005G017082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge10 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge9.trans hBridge8
  have hInt11 : (742593847898031801106781613442994160527790748479068351652024165212536943957067713220791328753976234459750536578604546049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (699683474015830189046490707070038213729751923395205490908035737106390961584396960086902180350084968356728277333936989251969202303937188736471041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1259784540349665307632107861455498066643683840751940103413390506722425187610978533310787535155995787329124251649 : Int) * (16598133560333765040129 : Int) * (699683474015830189046490707070038213729751923395205490908035737106390961584396960086902180350084968356728277333936989251969202303937188736471041 : Int) = (20910072057967425915039913489857882516821196003775483719028627657165265803427236905192539101113846077786093938938012346022055579422721 : Int) * 742593847898031801106781613442994160527790748479068351652024165212536943957067713220791328753976234459750536578604546049 * 942215554298405946513409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P08LogP5 * (q11EdgeS005G017082P08LogY ^ 2)) = N3.frac (20910072057967425915039913489857882516821196003775483719028627657165265803427236905192539101113846077786093938938012346022055579422721) (699683474015830189046490707070038213729751923395205490908035737106390961584396960086902180350084968356728277333936989251969202303937188736471041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (699683474015830189046490707070038213729751923395205490908035737106390961584396960086902180350084968356728277333936989251969202303937188736471041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (699683474015830189046490707070038213729751923395205490908035737106390961584396960086902180350084968356728277333936989251969202303937188736471041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20910072057967425915039913489857882516821196003775483719028627657165265803427236905192539101113846077786093938938012346022055579422721 : Int) * 699683474015830189046490707070038213729751923395205490908035737106390961584396960086902180350084968356728277333936989251969202303937188736471041 = (20910072057967425915039913489857882516821196003775483719028627657165265803427236905192539101113846077786093938938012346022055579422721 : Int) * 699683474015830189046490707070038213729751923395205490908035737106390961584396960086902180350084968356728277333936989251969202303937188736471041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P08LogP5 * (q11EdgeS005G017082P08LogY ^ 2)) = q11EdgeS005G017082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P08LogY ^ 2) 5 q11EdgeS005G017082P08LogP5 q11EdgeS005G017082P08LogP6 q11EdgeS005G017082P08LogP5_exact hBridge19
def q11EdgeS005G017082P08LogPositive : QI := ⟨((468524648385 : Rat) / 1099511627776), ((468524648405 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G017082P08LogPositive_exact : logPos q11EdgeS005G017082P08LogArgument q11EdgeS005G017082P08LogK = q11EdgeS005G017082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082P08LogArgument q11EdgeS005G017082P08LogK q11EdgeS005G017082P08LogDown q11EdgeS005G017082P08LogUp q11EdgeS005G017082P08LogY q11EdgeS005G017082P08LogH0 q11EdgeS005G017082P08LogP6 q11EdgeS005G017082P08LogPositive
    q11EdgeS005G017082P08LogDown_exact q11EdgeS005G017082P08LogUp_exact q11EdgeS005G017082P08LogY_exact q11EdgeS005G017082P08LogH0_exact q11EdgeS005G017082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P08LogDown = N3.frac (420922070015) (549755813888) := by simp only [q11EdgeS005G017082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P08LogUp = N3.frac (841844140031) (1099511627776) := by simp only [q11EdgeS005G017082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P08LogY = N3.frac (-128833743873) (970677883903) := by simp only [q11EdgeS005G017082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082P08LogH0 = N3.frac (41085057920054802593859422409064765812599397986790078256851052265941352641860545275736622468600036074207177043792787090324) (40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695) := by simp only [q11EdgeS005G017082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P08LogP6 = N3.frac (20910072057967425915039913489857882516821196003775483719028627657165265803427236905192539101113846077786093938938012346022055579422721) (699683474015830189046490707070038213729751923395205490908035737106390961584396960086902180350084968356728277333936989251969202303937188736471041) := by simp only [q11EdgeS005G017082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (420922070015 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (970677883903 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-128833743873 : Int) * 1 < (0 : Int) * 970677883903 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G017082P08LogY) = N3.frac (128833743873) (970677883903) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-128833743873) (970677883903))
  have hInt18 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-128833743873 : Int) * (41085057920054802593859422409064765812599397986790078256851052265941352641860545275736622468600036074207177043792787090324 : Int) * (39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585 : Int) = (-5293141829079710547500860869217166672169157556584104779560774775140824507500633388238372180525714032462967868798365236479623132584852 : Int) * 970677883903 * 40842661634391749060872988739364678829028491166348759340861329086689531917638724227143523081468692895286279511823250032695 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogH0) = N3.frac (-5293141829079710547500860869217166672169157556584104779560774775140824507500633388238372180525714032462967868798365236479623132584852) (39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-5293141829079710547500860869217166672169157556584104779560774775140824507500633388238372180525714032462967868798365236479623132584852 : Int) * (39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585 : Int) = (-10586283658159421095001721738434333344338315113168209559121549550281649015001266776476744361051428064925935737596730472959246265169704 : Int) * 1 * 39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogH0)) = N3.frac (-10586283658159421095001721738434333344338315113168209559121549550281649015001266776476744361051428064925935737596730472959246265169704) (39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (699683474015830189046490707070038213729751923395205490908035737106390961584396960086902180350084968356728277333936989251969202303937188736471041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (679167273959585733427432048826898934516541638114402225090458435272732394968147805359500159408777344810757719474868475215040320168112662608144436397719553023 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128833743873 : Int) * (20910072057967425915039913489857882516821196003775483719028627657165265803427236905192539101113846077786093938938012346022055579422721 : Int) * (679167273959585733427432048826898934516541638114402225090458435272732394968147805359500159408777344810757719474868475215040320168112662608144436397719553023 : Int) = (2693922867882149359315354873124428019342266580087941810454015711937913907750710205035668766303438894599439261410257584211117358928317446510738433 : Int) * 970677883903 * 699683474015830189046490707070038213729751923395205490908035737106390961584396960086902180350084968356728277333936989251969202303937188736471041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G017082P08LogY) * q11EdgeS005G017082P08LogP6) = N3.frac (2693922867882149359315354873124428019342266580087941810454015711937913907750710205035668766303438894599439261410257584211117358928317446510738433) (679167273959585733427432048826898934516541638114402225090458435272732394968147805359500159408777344810757719474868475215040320168112662608144436397719553023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (970677883903 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-128833743873 : Int) * (-128833743873 : Int) * (942215554298405946513409 : Int) = (16598133560333765040129 : Int) * 970677883903 * 970677883903 := by decide +kernel
  have hBridge37 : (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) = N3.frac (16598133560333765040129) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G017082P08LogY ^ 2) = (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogY) := pow_two q11EdgeS005G017082P08LogY
  have hBridge39 : (q11EdgeS005G017082P08LogY ^ 2) = N3.frac (16598133560333765040129) (942215554298405946513409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 942215554298405946513409 - (16598133560333765040129 : Int) * 1) * (942215554298405946513409 : Int) = (925617420738072181473280 : Int) * 1 * 942215554298405946513409 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G017082P08LogY ^ 2)) = N3.frac (925617420738072181473280) (942215554298405946513409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (679167273959585733427432048826898934516541638114402225090458435272732394968147805359500159408777344810757719474868475215040320168112662608144436397719553023 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (942215554298405946513409 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (667203016872593523916769665362509698087901773283426380564248115789048302097318693487320742785218018108130951822351992786154489460548529320822273996918620160 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (925617420738072181473280 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2693922867882149359315354873124428019342266580087941810454015711937913907750710205035668766303438894599439261410257584211117358928317446510738433 : Int) * 942215554298405946513409 * (667203016872593523916769665362509698087901773283426380564248115789048302097318693487320742785218018108130951822351992786154489460548529320822273996918620160 : Int) = (2693922867882149359315354873124428019342266580087941810454015711937913907750710205035668766303438894599439261410257584211117358928317446510738433 : Int) * 679167273959585733427432048826898934516541638114402225090458435272732394968147805359500159408777344810757719474868475215040320168112662608144436397719553023 * (925617420738072181473280 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G017082P08LogY) * q11EdgeS005G017082P08LogP6) / ((1 : Rat) - (q11EdgeS005G017082P08LogY ^ 2))) = N3.frac (2693922867882149359315354873124428019342266580087941810454015711937913907750710205035668766303438894599439261410257584211117358928317446510738433) (667203016872593523916769665362509698087901773283426380564248115789048302097318693487320742785218018108130951822351992786154489460548529320822273996918620160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (667203016872593523916769665362509698087901773283426380564248115789048302097318693487320742785218018108130951822351992786154489460548529320822273996918620160 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (333601508436296761958384832681254849043950886641713190282124057894524151048659346743660371392609009054065475911175996393077244730274264660411136998459310080 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2693922867882149359315354873124428019342266580087941810454015711937913907750710205035668766303438894599439261410257584211117358928317446510738433 : Int) * (333601508436296761958384832681254849043950886641713190282124057894524151048659346743660371392609009054065475911175996393077244730274264660411136998459310080 : Int) = (2693922867882149359315354873124428019342266580087941810454015711937913907750710205035668766303438894599439261410257584211117358928317446510738433 : Int) * 1 * 667203016872593523916769665362509698087901773283426380564248115789048302097318693487320742785218018108130951822351992786154489460548529320822273996918620160 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G017082P08LogY) * q11EdgeS005G017082P08LogP6) / ((1 : Rat) - (q11EdgeS005G017082P08LogY ^ 2)))) = N3.frac (2693922867882149359315354873124428019342266580087941810454015711937913907750710205035668766303438894599439261410257584211117358928317446510738433) (333601508436296761958384832681254849043950886641713190282124057894524151048659346743660371392609009054065475911175996393077244730274264660411136998459310080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G017082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G017082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G017082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G017082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((841844140031 : Int) * 549755813888 - (420922070015 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G017082P08LogUp - q11EdgeS005G017082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (841844140030 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (420922070015 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (841844140030 : Int) = (1 : Int) * 1099511627776 * (420922070015 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082P08LogUp - q11EdgeS005G017082P08LogDown) / q11EdgeS005G017082P08LogDown) = N3.frac (1) (841844140030) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (333601508436296761958384832681254849043950886641713190282124057894524151048659346743660371392609009054065475911175996393077244730274264660411136998459310080 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (733923318559852876308446631898760667896691950611769018620672927367953132307050562836052817063739819918944047004587192064769938406603382252904501396610482176 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-10586283658159421095001721738434333344338315113168209559121549550281649015001266776476744361051428064925935737596730472959246265169704 : Int) * 333601508436296761958384832681254849043950886641713190282124057894524151048659346743660371392609009054065475911175996393077244730274264660411136998459310080 - (2693922867882149359315354873124428019342266580087941810454015711937913907750710205035668766303438894599439261410257584211117358928317446510738433 : Int) * 39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585) * (733923318559852876308446631898760667896691950611769018620672927367953132307050562836052817063739819918944047004587192064769938406603382252904501396610482176 : Int) = (-195976971503269165827775274072624225674676894508568420091857195724198854074823544083249689226534492867546158863378716949061101038204264028357095158002454735 : Int) * 39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585 * 333601508436296761958384832681254849043950886641713190282124057894524151048659346743660371392609009054065475911175996393077244730274264660411136998459310080 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082P08LogY) * q11EdgeS005G017082P08LogP6) / ((1 : Rat) - (q11EdgeS005G017082P08LogY ^ 2))))) = N3.frac (-195976971503269165827775274072624225674676894508568420091857195724198854074823544083249689226534492867546158863378716949061101038204264028357095158002454735) (733923318559852876308446631898760667896691950611769018620672927367953132307050562836052817063739819918944047004587192064769938406603382252904501396610482176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G017082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (733923318559852876308446631898760667896691950611769018620672927367953132307050562836052817063739819918944047004587192064769938406603382252904501396610482176 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (349961909561087072519515338849430402706476187997707852659546340640999380258107453744913490802640829047653220655721279175171822741796198965503931711488000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-195976971503269165827775274072624225674676894508568420091857195724198854074823544083249689226534492867546158863378716949061101038204264028357095158002454735 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 733923318559852876308446631898760667896691950611769018620672927367953132307050562836052817063739819918944047004587192064769938406603382252904501396610482176) * (349961909561087072519515338849430402706476187997707852659546340640999380258107453744913490802640829047653220655721279175171822741796198965503931711488000000000000000000000 : Int) = (149126008750768392705755995114817788506514886279545451570734986856713208591355863448905415396762008312553418527286208417246974180302321445804247677786588728528894785435621 : Int) * 733923318559852876308446631898760667896691950611769018620672927367953132307050562836052817063739819918944047004587192064769938406603382252904501396610482176 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082P08LogY) * q11EdgeS005G017082P08LogP6) / ((1 : Rat) - (q11EdgeS005G017082P08LogY ^ 2))))) + ((q11EdgeS005G017082P08LogK : Rat) * L2.lo)) = N3.frac (149126008750768392705755995114817788506514886279545451570734986856713208591355863448905415396762008312553418527286208417246974180302321445804247677786588728528894785435621) (349961909561087072519515338849430402706476187997707852659546340640999380258107453744913490802640829047653220655721279175171822741796198965503931711488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (333601508436296761958384832681254849043950886641713190282124057894524151048659346743660371392609009054065475911175996393077244730274264660411136998459310080 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3669616592799264381542233159493803339483459753058845093103364636839765661535252814180264085318699099594720235022935960323849692033016911264522506983052410880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-10586283658159421095001721738434333344338315113168209559121549550281649015001266776476744361051428064925935737596730472959246265169704 : Int) * 333601508436296761958384832681254849043950886641713190282124057894524151048659346743660371392609009054065475911175996393077244730274264660411136998459310080 + (2693922867882149359315354873124428019342266580087941810454015711937913907750710205035668766303438894599439261410257584211117358928317446510738433 : Int) * 39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585) * (3669616592799264381542233159493803339483459753058845093103364636839765661535252814180264085318699099594720235022935960323849692033016911264522506983052410880 : Int) = (-979884857457079526045469084458183321164647056117312235697351258791005924711483614445732821621887751479055138635705920994279838338376738245362491966776028149 : Int) * 39645068368237626426931180243377654042382599734648342079876679999231898485355134513252254098992268692939856159926376211092458164208585 * 333601508436296761958384832681254849043950886641713190282124057894524151048659346743660371392609009054065475911175996393077244730274264660411136998459310080 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082P08LogY) * q11EdgeS005G017082P08LogP6) / ((1 : Rat) - (q11EdgeS005G017082P08LogY ^ 2))))) = N3.frac (-979884857457079526045469084458183321164647056117312235697351258791005924711483614445732821621887751479055138635705920994279838338376738245362491966776028149) (3669616592799264381542233159493803339483459753058845093103364636839765661535252814180264085318699099594720235022935960323849692033016911264522506983052410880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3669616592799264381542233159493803339483459753058845093103364636839765661535252814180264085318699099594720235022935960323849692033016911264522506983052410880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (841844140030 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (3669616592799264381542233159493803339483459753058845093103364636839765661535252814180264085318699099594720235022935960323849692033016911264522506983052410880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-979884857457079526045469084458183321164647056117312235697351258791005924711483614445732821621887751479055138635705920994279838338376738245362491966776028149 : Int) * 841844140030 + (1 : Int) * 3669616592799264381542233159493803339483459753058845093103364636839765661535252814180264085318699099594720235022935960323849692033016911264522506983052410880) * (3669616592799264381542233159493803339483459753058845093103364636839765661535252814180264085318699099594720235022935960323849692033016911264522506983052410880 : Int) = (-979884857452720504679983908377278751493274554493267807824589072364287436127553801732399260337277209144246722876524574477753043289559215039025875767161662453 : Int) * 3669616592799264381542233159493803339483459753058845093103364636839765661535252814180264085318699099594720235022935960323849692033016911264522506983052410880 * 841844140030 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082P08LogY) * q11EdgeS005G017082P08LogP6) / ((1 : Rat) - (q11EdgeS005G017082P08LogY ^ 2))))) + ((q11EdgeS005G017082P08LogUp - q11EdgeS005G017082P08LogDown) / q11EdgeS005G017082P08LogDown)) = N3.frac (-979884857452720504679983908377278751493274554493267807824589072364287436127553801732399260337277209144246722876524574477753043289559215039025875767161662453) (3669616592799264381542233159493803339483459753058845093103364636839765661535252814180264085318699099594720235022935960323849692033016911264522506983052410880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G017082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3669616592799264381542233159493803339483459753058845093103364636839765661535252814180264085318699099594720235022935960323849692033016911264522506983052410880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (349961909561087072519515338849430402706476187997707852659546340640999380258107453744913490802640829047653220655721279175171822741796198965503931711488000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-979884857452720504679983908377278751493274554493267807824589072364287436127553801732399260337277209144246722876524574477753043289559215039025875767161662453 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3669616592799264381542233159493803339483459753058845093103364636839765661535252814180264085318699099594720235022935960323849692033016911264522506983052410880) * (349961909561087072519515338849430402706476187997707852659546340640999380258107453744913490802640829047653220655721279175171822741796198965503931711488000000000000000000000 : Int) = (149126008756836176487051969710711804892704552189223729156163259677163579316955846980923023224609537533865401209103044714010125552876654738105754646750557781154982213240859 : Int) * 3669616592799264381542233159493803339483459753058845093103364636839765661535252814180264085318699099594720235022935960323849692033016911264522506983052410880 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082P08LogY) * q11EdgeS005G017082P08LogP6) / ((1 : Rat) - (q11EdgeS005G017082P08LogY ^ 2))))) + ((q11EdgeS005G017082P08LogUp - q11EdgeS005G017082P08LogDown) / q11EdgeS005G017082P08LogDown)) + ((q11EdgeS005G017082P08LogK : Rat) * L2.hi)) = N3.frac (149126008756836176487051969710711804892704552189223729156163259677163579316955846980923023224609537533865401209103044714010125552876654738105754646750557781154982213240859) (349961909561087072519515338849430402706476187997707852659546340640999380258107453744913490802640829047653220655721279175171822741796198965503931711488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (349961909561087072519515338849430402706476187997707852659546340640999380258107453744913490802640829047653220655721279175171822741796198965503931711488000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (468524648385 : Int) * 349961909561087072519515338849430402706476187997707852659546340640999380258107453744913490802640829047653220655721279175171822741796198965503931711488000000000000000000000 ≤ (149126008750768392705755995114817788506514886279545451570734986856713208591355863448905415396762008312553418527286208417246974180302321445804247677786588728528894785435621 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (149126008750768392705755995114817788506514886279545451570734986856713208591355863448905415396762008312553418527286208417246974180302321445804247677786588728528894785435621 : Int) * 1099511627776 < ((468524648385 : Int)+1) * 349961909561087072519515338849430402706476187997707852659546340640999380258107453744913490802640829047653220655721279175171822741796198965503931711488000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082P08LogY) * q11EdgeS005G017082P08LogP6) / ((1 : Rat) - (q11EdgeS005G017082P08LogY ^ 2))))) + ((q11EdgeS005G017082P08LogK : Rat) * L2.lo))) = N3.frac (468524648385) 1099511627776 := root129_rdn_cert (468524648385 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (349961909561087072519515338849430402706476187997707852659546340640999380258107453744913490802640829047653220655721279175171822741796198965503931711488000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((468524648405 : Int)-1) * 349961909561087072519515338849430402706476187997707852659546340640999380258107453744913490802640829047653220655721279175171822741796198965503931711488000000000000000000000 < (149126008756836176487051969710711804892704552189223729156163259677163579316955846980923023224609537533865401209103044714010125552876654738105754646750557781154982213240859 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (149126008756836176487051969710711804892704552189223729156163259677163579316955846980923023224609537533865401209103044714010125552876654738105754646750557781154982213240859 : Int) * 1099511627776 ≤ (468524648405 : Int) * 349961909561087072519515338849430402706476187997707852659546340640999380258107453744913490802640829047653220655721279175171822741796198965503931711488000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082P08LogY) * q11EdgeS005G017082P08LogP6) / ((1 : Rat) - (q11EdgeS005G017082P08LogY ^ 2))))) + ((q11EdgeS005G017082P08LogUp - q11EdgeS005G017082P08LogDown) / q11EdgeS005G017082P08LogDown)) + ((q11EdgeS005G017082P08LogK : Rat) * L2.hi))) = N3.frac (468524648405) 1099511627776 := root129_rup_cert (468524648405 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G017082P08LogPositive.lo = N3.frac (468524648385) (1099511627776) := by simp only [q11EdgeS005G017082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G017082P08LogPositive.hi = N3.frac (468524648405) (1099511627776) := by simp only [q11EdgeS005G017082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (468524648385 : Int) * 1099511627776 = (468524648385 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082P08LogY) * q11EdgeS005G017082P08LogP6) / ((1 : Rat) - (q11EdgeS005G017082P08LogY ^ 2))))) + ((q11EdgeS005G017082P08LogK : Rat) * L2.lo))) = q11EdgeS005G017082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (468524648405 : Int) * 1099511627776 = (468524648405 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G017082P08LogY * q11EdgeS005G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082P08LogY) * q11EdgeS005G017082P08LogP6) / ((1 : Rat) - (q11EdgeS005G017082P08LogY ^ 2))))) + ((q11EdgeS005G017082P08LogUp - q11EdgeS005G017082P08LogDown) / q11EdgeS005G017082P08LogDown)) + ((q11EdgeS005G017082P08LogK : Rat) * L2.hi))) = q11EdgeS005G017082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G017082P08LogValue : QI := ⟨((468524648385 : Rat) / 1099511627776), ((468524648405 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G017082P08LogValue_exact : logI q11EdgeS005G017082P08LogArgument = q11EdgeS005G017082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082P08LogArgument q11EdgeS005G017082P08LogK q11EdgeS005G017082P08LogPositive q11EdgeS005G017082P08LogValue q11EdgeS005G017082P08LogK_exact q11EdgeS005G017082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P08LogArgument = N3.frac (31593875976942687075359373038710423821183761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20631986582389615662979396202888244025000000 < (31593875976942687075359373038710423821183761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P08LogPositive.lo = N3.frac (468524648385) (1099511627776) := by simp only [q11EdgeS005G017082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082P08LogPositive.hi = N3.frac (468524648405) (1099511627776) := by simp only [q11EdgeS005G017082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082P08LogValue.lo = N3.frac (468524648385) (1099511627776) := by simp only [q11EdgeS005G017082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082P08LogValue.hi = N3.frac (468524648405) (1099511627776) := by simp only [q11EdgeS005G017082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (468524648385 : Int) * 1099511627776 = (468524648385 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082P08LogPositive.lo = q11EdgeS005G017082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (468524648405 : Int) * 1099511627776 = (468524648405 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082P08LogPositive.hi = q11EdgeS005G017082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082P08AtanMagnitude : Rat := ((3164300977724097470569 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082P08AtanReduced : Rat := ((3164300977724097470569 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082P08AtanRatio : Rat := ((-1279426876128610117724 : Rat) / 28075077315872292411707)
def q11EdgeS005G017082P08AtanDown : Rat := ((-25053265417 : Rat) / 549755813888)
def q11EdgeS005G017082P08AtanUp : Rat := ((-50106530833 : Rat) / 1099511627776)
def q11EdgeS005G017082P08AtanIndex : Nat := 3
theorem q11EdgeS005G017082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082P08AtanArgument = q11EdgeS005G017082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082P08AtanArgument = N3.frac (-3164300977724097470569) (4645543595675000000000) := by simp only [q11EdgeS005G017082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3164300977724097470569 : Int) * 1 < (0 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G017082P08AtanArgument) = N3.frac (3164300977724097470569) (4645543595675000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3164300977724097470569) (4645543595675000000000))
  have hBridge8 : q11EdgeS005G017082P08AtanMagnitude = N3.frac (3164300977724097470569) (4645543595675000000000) := by simp only [q11EdgeS005G017082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3164300977724097470569 : Int) * 4645543595675000000000 = (3164300977724097470569 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G017082P08AtanArgument) = q11EdgeS005G017082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G017082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082P08AtanMagnitude = q11EdgeS005G017082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G017082P08AtanMagnitude = N3.frac (3164300977724097470569) (4645543595675000000000) := by simp only [q11EdgeS005G017082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3164300977724097470569 : Int) * 1 ≤ (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082P08AtanReduced = N3.frac (3164300977724097470569) (4645543595675000000000) := by simp only [q11EdgeS005G017082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3164300977724097470569 : Int) * 4645543595675000000000 = (3164300977724097470569 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P08AtanMagnitude = q11EdgeS005G017082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082P08AtanIndex_exact : atIdx q11EdgeS005G017082P08AtanReduced = q11EdgeS005G017082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G017082P08AtanReduced = N3.frac (3164300977724097470569) (4645543595675000000000) := by simp only [q11EdgeS005G017082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 4645543595675000000000 ≤ (3164300977724097470569 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 4645543595675000000000 ≤ (3164300977724097470569 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 4645543595675000000000 ≤ (3164300977724097470569 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G017082P08AtanIndex]
theorem q11EdgeS005G017082P08AtanRatio_exact : (q11EdgeS005G017082P08AtanReduced - (q11EdgeS005G017082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082P08AtanReduced * ((q11EdgeS005G017082P08AtanIndex : Rat) / 4)) = q11EdgeS005G017082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G017082P08AtanReduced = N3.frac (3164300977724097470569) (4645543595675000000000) := by simp only [q11EdgeS005G017082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G017082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G017082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G017082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3164300977724097470569 : Int) * 4 - (3 : Int) * 4645543595675000000000) * (4645543595675000000000 : Int) = (-319856719032152529431 : Int) * 4645543595675000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082P08AtanReduced - ((q11EdgeS005G017082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-319856719032152529431) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18582174382700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3164300977724097470569 : Int) * (3 : Int) * (18582174382700000000000 : Int) = (9492902933172292411707 : Int) * 4645543595675000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P08AtanReduced * ((q11EdgeS005G017082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (9492902933172292411707) (18582174382700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18582174382700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18582174382700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 18582174382700000000000 + (9492902933172292411707 : Int) * 1) * (18582174382700000000000 : Int) = (28075077315872292411707 : Int) * 1 * 18582174382700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082P08AtanReduced * ((q11EdgeS005G017082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28075077315872292411707) (18582174382700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (18582174382700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28075077315872292411707 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28075077315872292411707 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-319856719032152529431 : Int) * 18582174382700000000000 * (28075077315872292411707 : Int) = (-1279426876128610117724 : Int) * 4645543595675000000000 * (28075077315872292411707 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082P08AtanReduced - ((q11EdgeS005G017082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P08AtanReduced * ((q11EdgeS005G017082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1279426876128610117724) (28075077315872292411707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082P08AtanRatio = N3.frac (-1279426876128610117724) (28075077315872292411707) := by simp only [q11EdgeS005G017082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (28075077315872292411707 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (28075077315872292411707 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1279426876128610117724 : Int) * 28075077315872292411707 = (-1279426876128610117724 : Int) * 28075077315872292411707 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082P08AtanReduced - ((q11EdgeS005G017082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P08AtanReduced * ((q11EdgeS005G017082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082P08AtanDown_exact : rdn q11EdgeS005G017082P08AtanRatio = q11EdgeS005G017082P08AtanDown := by
  have hBridge1 : q11EdgeS005G017082P08AtanRatio = N3.frac (-1279426876128610117724) (28075077315872292411707) := by simp only [q11EdgeS005G017082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (28075077315872292411707 : Nat) := by decide +kernel
  have hInt3 : (-50106530834 : Int) * 28075077315872292411707 ≤ (-1279426876128610117724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1279426876128610117724 : Int) * 1099511627776 < ((-50106530834 : Int)+1) * 28075077315872292411707 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082P08AtanRatio) = N3.frac (-50106530834) 1099511627776 := root129_rdn_cert (-50106530834 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-50106530834 : Int) * 549755813888 = (-25053265417 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082P08AtanRatio) = q11EdgeS005G017082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082P08AtanUp_exact : rup q11EdgeS005G017082P08AtanRatio = q11EdgeS005G017082P08AtanUp := by
  have hBridge1 : q11EdgeS005G017082P08AtanRatio = N3.frac (-1279426876128610117724) (28075077315872292411707) := by simp only [q11EdgeS005G017082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (28075077315872292411707 : Nat) := by decide +kernel
  have hInt3 : ((-50106530833 : Int)-1) * 28075077315872292411707 < (-1279426876128610117724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1279426876128610117724 : Int) * 1099511627776 ≤ (-50106530833 : Int) * 28075077315872292411707 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082P08AtanRatio) = N3.frac (-50106530833) 1099511627776 := root129_rup_cert (-50106530833 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P08AtanUp = N3.frac (-50106530833) (1099511627776) := by simp only [q11EdgeS005G017082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-50106530833 : Int) * 1099511627776 = (-50106530833 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082P08AtanRatio) = q11EdgeS005G017082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082P08AtanH0 : Rat := ((8731747618956189371774635415410925140724079337238485253491153941367063097235120026543540021243796513329084445739013869717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G017082P08AtanH1 : Rat := ((9624982261626830645765520682688512945740012308527326635960530801329524653455232052677094553332987 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G017082P08AtanH2 : Rat := ((19103306583854817646233677508736967933269872317573382798452815111548306037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G017082P08AtanH3 : Rat := ((9028459266804390854327402737809463608464863991455 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G017082P08AtanH4 : Rat := ((3318897008967738396786983 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G017082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P08AtanP1 : Rat := ((627666108054648183889 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G017082P08AtanP2 : Rat := ((393964743200469289784740292026365959164321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G017082P08AtanP3 : Rat := ((247278317075387480624914005026226271677120701905489678775824369 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G017082P08AtanP4 : Rat := ((155208218885011713499063405086622607052413667173581055063171838846118642524679391041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G017082P08AtanP5 : Rat := ((97418938685649249033080471781163615223846088684993871599033462603485348420577772473114273010377107138449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G017082P08AtanP6 : Rat := ((61146566095635867669280959100201331144792927887081722342708017324075231017187669572314140201409593549870938742629815534248161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G017082P08AtanH6_exact : hsum (-q11EdgeS005G017082P08AtanDown ^ 2) 6 0 = q11EdgeS005G017082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge8 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (-627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082P08AtanH5_exact : hsum (-q11EdgeS005G017082P08AtanDown ^ 2) 5 1 = q11EdgeS005G017082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge8 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (-627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-627666108054648183889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH6)) = q11EdgeS005G017082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P08AtanDown ^ 2) 5 0 q11EdgeS005G017082P08AtanH6 q11EdgeS005G017082P08AtanH5 q11EdgeS005G017082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c0180cc00f0a7759 : q11EdgeS005G017082P08AtanH4 = N3.frac (3318897008967738396786983) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanH4_exact : hsum (-q11EdgeS005G017082P08AtanDown ^ 2) 4 2 = q11EdgeS005G017082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge8 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (-627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P08AtanH4 = N3.frac (3318897008967738396786983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c0180cc00f0a7759
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-627666108054648183889 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-627666108054648183889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH5) = N3.frac (-627666108054648183889) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-627666108054648183889 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318897008967738396786983 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH5)) = N3.frac (3318897008967738396786983) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318897008967738396786983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318897008967738396786983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH5)) = q11EdgeS005G017082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P08AtanDown ^ 2) 4 1 q11EdgeS005G017082P08AtanH5 q11EdgeS005G017082P08AtanH4 q11EdgeS005G017082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5a5aca19ab807a33 : q11EdgeS005G017082P08AtanH3 = N3.frac (9028459266804390854327402737809463608464863991455) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanH3_exact : hsum (-q11EdgeS005G017082P08AtanDown ^ 2) 3 3 = q11EdgeS005G017082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge8 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (-627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P08AtanH3 = N3.frac (9028459266804390854327402737809463608464863991455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5a5aca19ab807a33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P08AtanH4 = N3.frac (3318897008967738396786983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c0180cc00f0a7759
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-627666108054648183889 : Int) * (3318897008967738396786983 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2083159168652993151128166374648225093745516887 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH4) = N3.frac (-2083159168652993151128166374648225093745516887) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2083159168652993151128166374648225093745516887 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9028459266804390854327402737809463608464863991455 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH4)) = N3.frac (9028459266804390854327402737809463608464863991455) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9028459266804390854327402737809463608464863991455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9028459266804390854327402737809463608464863991455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH4)) = q11EdgeS005G017082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P08AtanDown ^ 2) 3 2 q11EdgeS005G017082P08AtanH4 q11EdgeS005G017082P08AtanH3 q11EdgeS005G017082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9fdb6a32159942e0 : q11EdgeS005G017082P08AtanH2 = N3.frac (19103306583854817646233677508736967933269872317573382798452815111548306037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanH2_exact : hsum (-q11EdgeS005G017082P08AtanDown ^ 2) 2 4 = q11EdgeS005G017082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge8 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (-627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P08AtanH2 = N3.frac (19103306583854817646233677508736967933269872317573382798452815111548306037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9fdb6a32159942e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P08AtanH3 = N3.frac (9028459266804390854327402737809463608464863991455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5a5aca19ab807a33
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-627666108054648183889 : Int) * (9028459266804390854327402737809463608464863991455 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5666857889725034507093148298989324184920350656585746491540407364668495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH3) = N3.frac (-5666857889725034507093148298989324184920350656585746491540407364668495) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5666857889725034507093148298989324184920350656585746491540407364668495 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19103306583854817646233677508736967933269872317573382798452815111548306037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH3)) = N3.frac (19103306583854817646233677508736967933269872317573382798452815111548306037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19103306583854817646233677508736967933269872317573382798452815111548306037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19103306583854817646233677508736967933269872317573382798452815111548306037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH3)) = q11EdgeS005G017082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P08AtanDown ^ 2) 2 3 q11EdgeS005G017082P08AtanH3 q11EdgeS005G017082P08AtanH2 q11EdgeS005G017082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d8659cbee8ff6f98 : q11EdgeS005G017082P08AtanH1 = N3.frac (9624982261626830645765520682688512945740012308527326635960530801329524653455232052677094553332987) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanH1_exact : hsum (-q11EdgeS005G017082P08AtanDown ^ 2) 1 5 = q11EdgeS005G017082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge8 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (-627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P08AtanH1 = N3.frac (9624982261626830645765520682688512945740012308527326635960530801329524653455232052677094553332987) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d8659cbee8ff6f98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P08AtanH2 = N3.frac (19103306583854817646233677508736967933269872317573382798452815111548306037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9fdb6a32159942e0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-627666108054648183889 : Int) * (19103306583854817646233677508736967933269872317573382798452815111548306037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-11990498094462890040143655693646008815158485698977853448973327712130749969142303871816424837893 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH2) = N3.frac (-11990498094462890040143655693646008815158485698977853448973327712130749969142303871816424837893) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-11990498094462890040143655693646008815158485698977853448973327712130749969142303871816424837893 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9624982261626830645765520682688512945740012308527326635960530801329524653455232052677094553332987 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH2)) = N3.frac (9624982261626830645765520682688512945740012308527326635960530801329524653455232052677094553332987) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9624982261626830645765520682688512945740012308527326635960530801329524653455232052677094553332987 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9624982261626830645765520682688512945740012308527326635960530801329524653455232052677094553332987 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH2)) = q11EdgeS005G017082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P08AtanDown ^ 2) 1 4 q11EdgeS005G017082P08AtanH2 q11EdgeS005G017082P08AtanH1 q11EdgeS005G017082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ab3472a6f85e35f : q11EdgeS005G017082P08AtanH0 = N3.frac (8731747618956189371774635415410925140724079337238485253491153941367063097235120026543540021243796513329084445739013869717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanH0_exact : hsum (-q11EdgeS005G017082P08AtanDown ^ 2) 0 6 = q11EdgeS005G017082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge8 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (-627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P08AtanH0 = N3.frac (8731747618956189371774635415410925140724079337238485253491153941367063097235120026543540021243796513329084445739013869717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ab3472a6f85e35f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P08AtanH1 = N3.frac (9624982261626830645765520682688512945740012308527326635960530801329524653455232052677094553332987) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d8659cbee8ff6f98
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-627666108054648183889 : Int) * (9624982261626830645765520682688512945740012308527326635960530801329524653455232052677094553332987 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6041275156250338340364517196922656690403643379932199593059603958468162812101398643687663439482379176193377391425646443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH1) = N3.frac (-6041275156250338340364517196922656690403643379932199593059603958468162812101398643687663439482379176193377391425646443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6041275156250338340364517196922656690403643379932199593059603958468162812101398643687663439482379176193377391425646443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8731747618956189371774635415410925140724079337238485253491153941367063097235120026543540021243796513329084445739013869717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH1)) = N3.frac (8731747618956189371774635415410925140724079337238485253491153941367063097235120026543540021243796513329084445739013869717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8731747618956189371774635415410925140724079337238485253491153941367063097235120026543540021243796513329084445739013869717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8731747618956189371774635415410925140724079337238485253491153941367063097235120026543540021243796513329084445739013869717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P08AtanDown ^ 2)) * q11EdgeS005G017082P08AtanH1)) = q11EdgeS005G017082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P08AtanDown ^ 2) 0 5 q11EdgeS005G017082P08AtanH1 q11EdgeS005G017082P08AtanH0 q11EdgeS005G017082P08AtanH1_exact hBridge33
theorem q11EdgeS005G017082P08AtanP0_exact : (q11EdgeS005G017082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G017082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1455bb6c833b4b11 : q11EdgeS005G017082P08AtanP1 = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanP1_exact : (q11EdgeS005G017082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G017082P08AtanP1 = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1455bb6c833b4b11
  have hBridge2 : q11EdgeS005G017082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge10 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (627666108054648183889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P08AtanP0 * (q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (627666108054648183889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (627666108054648183889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P08AtanP0 * (q11EdgeS005G017082P08AtanDown ^ 2)) = q11EdgeS005G017082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P08AtanDown ^ 2) 0 q11EdgeS005G017082P08AtanP0 q11EdgeS005G017082P08AtanP1 q11EdgeS005G017082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_83b464849a616490 : q11EdgeS005G017082P08AtanP2 = N3.frac (393964743200469289784740292026365959164321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanP2_exact : (q11EdgeS005G017082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G017082P08AtanP2 = N3.frac (393964743200469289784740292026365959164321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_83b464849a616490
  have hBridge2 : q11EdgeS005G017082P08AtanP1 = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1455bb6c833b4b11
  have hBridge3 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge10 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (627666108054648183889 : Int) * (627666108054648183889 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (393964743200469289784740292026365959164321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P08AtanP1 * (q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (393964743200469289784740292026365959164321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (393964743200469289784740292026365959164321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (393964743200469289784740292026365959164321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P08AtanP1 * (q11EdgeS005G017082P08AtanDown ^ 2)) = q11EdgeS005G017082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P08AtanDown ^ 2) 1 q11EdgeS005G017082P08AtanP1 q11EdgeS005G017082P08AtanP2 q11EdgeS005G017082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87a802c11c51c903 : q11EdgeS005G017082P08AtanP3 = N3.frac (247278317075387480624914005026226271677120701905489678775824369) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanP3_exact : (q11EdgeS005G017082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G017082P08AtanP3 = N3.frac (247278317075387480624914005026226271677120701905489678775824369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_87a802c11c51c903
  have hBridge2 : q11EdgeS005G017082P08AtanP2 = N3.frac (393964743200469289784740292026365959164321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_83b464849a616490
  have hBridge3 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge10 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (393964743200469289784740292026365959164321 : Int) * (627666108054648183889 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (247278317075387480624914005026226271677120701905489678775824369 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P08AtanP2 * (q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (247278317075387480624914005026226271677120701905489678775824369) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (247278317075387480624914005026226271677120701905489678775824369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (247278317075387480624914005026226271677120701905489678775824369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P08AtanP2 * (q11EdgeS005G017082P08AtanDown ^ 2)) = q11EdgeS005G017082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P08AtanDown ^ 2) 2 q11EdgeS005G017082P08AtanP2 q11EdgeS005G017082P08AtanP3 q11EdgeS005G017082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f2fa007307d65110 : q11EdgeS005G017082P08AtanP4 = N3.frac (155208218885011713499063405086622607052413667173581055063171838846118642524679391041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanP4_exact : (q11EdgeS005G017082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G017082P08AtanP4 = N3.frac (155208218885011713499063405086622607052413667173581055063171838846118642524679391041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f2fa007307d65110
  have hBridge2 : q11EdgeS005G017082P08AtanP3 = N3.frac (247278317075387480624914005026226271677120701905489678775824369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_87a802c11c51c903
  have hBridge3 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge10 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (247278317075387480624914005026226271677120701905489678775824369 : Int) * (627666108054648183889 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (155208218885011713499063405086622607052413667173581055063171838846118642524679391041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P08AtanP3 * (q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (155208218885011713499063405086622607052413667173581055063171838846118642524679391041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155208218885011713499063405086622607052413667173581055063171838846118642524679391041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (155208218885011713499063405086622607052413667173581055063171838846118642524679391041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P08AtanP3 * (q11EdgeS005G017082P08AtanDown ^ 2)) = q11EdgeS005G017082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P08AtanDown ^ 2) 3 q11EdgeS005G017082P08AtanP3 q11EdgeS005G017082P08AtanP4 q11EdgeS005G017082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d04c5f11d547328d : q11EdgeS005G017082P08AtanP5 = N3.frac (97418938685649249033080471781163615223846088684993871599033462603485348420577772473114273010377107138449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanP5_exact : (q11EdgeS005G017082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G017082P08AtanP5 = N3.frac (97418938685649249033080471781163615223846088684993871599033462603485348420577772473114273010377107138449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d04c5f11d547328d
  have hBridge2 : q11EdgeS005G017082P08AtanP4 = N3.frac (155208218885011713499063405086622607052413667173581055063171838846118642524679391041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f2fa007307d65110
  have hBridge3 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge10 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155208218885011713499063405086622607052413667173581055063171838846118642524679391041 : Int) * (627666108054648183889 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (97418938685649249033080471781163615223846088684993871599033462603485348420577772473114273010377107138449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P08AtanP4 * (q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (97418938685649249033080471781163615223846088684993871599033462603485348420577772473114273010377107138449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97418938685649249033080471781163615223846088684993871599033462603485348420577772473114273010377107138449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (97418938685649249033080471781163615223846088684993871599033462603485348420577772473114273010377107138449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P08AtanP4 * (q11EdgeS005G017082P08AtanDown ^ 2)) = q11EdgeS005G017082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P08AtanDown ^ 2) 4 q11EdgeS005G017082P08AtanP4 q11EdgeS005G017082P08AtanP5 q11EdgeS005G017082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_18ff4ca91e110e91 : q11EdgeS005G017082P08AtanP6 = N3.frac (61146566095635867669280959100201331144792927887081722342708017324075231017187669572314140201409593549870938742629815534248161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanP6_exact : (q11EdgeS005G017082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G017082P08AtanP6 = N3.frac (61146566095635867669280959100201331144792927887081722342708017324075231017187669572314140201409593549870938742629815534248161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_18ff4ca91e110e91
  have hBridge2 : q11EdgeS005G017082P08AtanP5 = N3.frac (97418938685649249033080471781163615223846088684993871599033462603485348420577772473114273010377107138449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d04c5f11d547328d
  have hBridge3 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25053265417 : Int) * (-25053265417 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (627666108054648183889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P08AtanDown ^ 2) = (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanDown) := pow_two q11EdgeS005G017082P08AtanDown
  have hBridge10 : (q11EdgeS005G017082P08AtanDown ^ 2) = N3.frac (627666108054648183889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97418938685649249033080471781163615223846088684993871599033462603485348420577772473114273010377107138449 : Int) * (627666108054648183889 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (61146566095635867669280959100201331144792927887081722342708017324075231017187669572314140201409593549870938742629815534248161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P08AtanP5 * (q11EdgeS005G017082P08AtanDown ^ 2)) = N3.frac (61146566095635867669280959100201331144792927887081722342708017324075231017187669572314140201409593549870938742629815534248161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61146566095635867669280959100201331144792927887081722342708017324075231017187669572314140201409593549870938742629815534248161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (61146566095635867669280959100201331144792927887081722342708017324075231017187669572314140201409593549870938742629815534248161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P08AtanP5 * (q11EdgeS005G017082P08AtanDown ^ 2)) = q11EdgeS005G017082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P08AtanDown ^ 2) 5 q11EdgeS005G017082P08AtanP5 q11EdgeS005G017082P08AtanP6 q11EdgeS005G017082P08AtanP5_exact hBridge19
def q11EdgeS005G017082P08AtanSeries : QI := ⟨((-859505238432212187203984379870758703044741836765110528583842258537491601954559821314226566162959604980740451547242904654563672697161525495052477468234292913 : Rat) / (45045 * 2 ^ 507)), ((-859505238415046751362064773401315002985721543970886068181388388139465505887843766561376099049261122040955274979572538251461712148749985595824797828741521743 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G017082P08AtanShifted : QI := ⟨((1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G017082P08AtanPositive : QI := ⟨((1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G017082P08AtanValue : QI := ⟨((-164366266061 : Rat) / 274877906944), ((-328732532121 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2bc9c2351eb448e6 : q11EdgeS005G017082P08AtanSeries.lo = N3.frac (-859505238432212187203984379870758703044741836765110528583842258537491601954559821314226566162959604980740451547242904654563672697161525495052477468234292913) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b07c6214b3692ee : q11EdgeS005G017082P08AtanSeries.hi = N3.frac (-859505238415046751362064773401315002985721543970886068181388388139465505887843766561376099049261122040955274979572538251461712148749985595824797828741521743) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanSeries_exact : atser q11EdgeS005G017082P08AtanRatio = q11EdgeS005G017082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082P08AtanRatio q11EdgeS005G017082P08AtanDown q11EdgeS005G017082P08AtanUp q11EdgeS005G017082P08AtanH0 q11EdgeS005G017082P08AtanP6 q11EdgeS005G017082P08AtanSeries
    q11EdgeS005G017082P08AtanDown_exact q11EdgeS005G017082P08AtanUp_exact q11EdgeS005G017082P08AtanH0_exact q11EdgeS005G017082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P08AtanDown = N3.frac (-25053265417) (549755813888) := by simp only [q11EdgeS005G017082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P08AtanUp = N3.frac (-50106530833) (1099511627776) := by simp only [q11EdgeS005G017082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P08AtanH0 = N3.frac (8731747618956189371774635415410925140724079337238485253491153941367063097235120026543540021243796513329084445739013869717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ab3472a6f85e35f
  have hBridge7 : q11EdgeS005G017082P08AtanP6 = N3.frac (61146566095635867669280959100201331144792927887081722342708017324075231017187669572314140201409593549870938742629815534248161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_18ff4ca91e110e91
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-25053265417 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-25053265417 : Int) * (8731747618956189371774635415410925140724079337238485253491153941367063097235120026543540021243796513329084445739013869717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-218758790651967192825984429370697959672078435198801222882754405554674687596817540878847393258982652513172730884705849189864259676989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanH0) = N3.frac (-218758790651967192825984429370697959672078435198801222882754405554674687596817540878847393258982652513172730884705849189864259676989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G017082P08AtanDown) = N3.frac (25053265417) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-25053265417) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (25053265417 : Int) * (61146566095635867669280959100201331144792927887081722342708017324075231017187669572314140201409593549870938742629815534248161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1531921149732098798103585045881665447307205679859599395421362992553890866749193574694881029368064384735007854414053021157268831077148137 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G017082P08AtanDown) * q11EdgeS005G017082P08AtanP6) = N3.frac (1531921149732098798103585045881665447307205679859599395421362992553890866749193574694881029368064384735007854414053021157268831077148137) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1531921149732098798103585045881665447307205679859599395421362992553890866749193574694881029368064384735007854414053021157268831077148137 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1531921149732098798103585045881665447307205679859599395421362992553890866749193574694881029368064384735007854414053021157268831077148137 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G017082P08AtanDown) * q11EdgeS005G017082P08AtanP6) / (13 : Rat)) = N3.frac (1531921149732098798103585045881665447307205679859599395421362992553890866749193574694881029368064384735007854414053021157268831077148137) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-218758790651967192825984429370697959672078435198801222882754405554674687596817540878847393258982652513172730884705849189864259676989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1531921149732098798103585045881665447307205679859599395421362992553890866749193574694881029368064384735007854414053021157268831077148137 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-859505238432212187203984379870758703044741836765110528583842258537491601954559821314226566162959604980740451547242904654563672697161525495052477468234292913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanH0) - (((-q11EdgeS005G017082P08AtanDown) * q11EdgeS005G017082P08AtanP6) / (13 : Rat))) = N3.frac (-859505238432212187203984379870758703044741836765110528583842258537491601954559821314226566162959604980740451547242904654563672697161525495052477468234292913) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-218758790651967192825984429370697959672078435198801222882754405554674687596817540878847393258982652513172730884705849189864259676989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1531921149732098798103585045881665447307205679859599395421362992553890866749193574694881029368064384735007854414053021157268831077148137 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-859505238432212176587770812227314032186897468805168978744906897110467791684514282915762859591048132345214918026556718440959241607774088875179478103597703503 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanH0) + (((-q11EdgeS005G017082P08AtanDown) * q11EdgeS005G017082P08AtanP6) / (13 : Rat))) = N3.frac (-859505238432212176587770812227314032186897468805168978744906897110467791684514282915762859591048132345214918026556718440959241607774088875179478103597703503) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-50106530833 : Int) * 549755813888 - (-25053265417 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G017082P08AtanUp - q11EdgeS005G017082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-859505238432212176587770812227314032186897468805168978744906897110467791684514282915762859591048132345214918026556718440959241607774088875179478103597703503 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-859505238415046751362064773401315002985721543970886068181388388139465505887843766561376099049261122040955274979572538251461712148749985595824797828741521743 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanH0) + (((-q11EdgeS005G017082P08AtanDown) * q11EdgeS005G017082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P08AtanUp - q11EdgeS005G017082P08AtanDown)) = N3.frac (-859505238415046751362064773401315002985721543970886068181388388139465505887843766561376099049261122040955274979572538251461712148749985595824797828741521743) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G017082P08AtanSeries.lo = N3.frac (-859505238432212187203984379870758703044741836765110528583842258537491601954559821314226566162959604980740451547242904654563672697161525495052477468234292913) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bc9c2351eb448e6
  have hBridge53 : q11EdgeS005G017082P08AtanSeries.hi = N3.frac (-859505238415046751362064773401315002985721543970886068181388388139465505887843766561376099049261122040955274979572538251461712148749985595824797828741521743) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b07c6214b3692ee
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-859505238432212187203984379870758703044741836765110528583842258537491601954559821314226566162959604980740451547242904654563672697161525495052477468234292913 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-859505238432212187203984379870758703044741836765110528583842258537491601954559821314226566162959604980740451547242904654563672697161525495052477468234292913 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanH0) - (((-q11EdgeS005G017082P08AtanDown) * q11EdgeS005G017082P08AtanP6) / (13 : Rat))) = q11EdgeS005G017082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-859505238415046751362064773401315002985721543970886068181388388139465505887843766561376099049261122040955274979572538251461712148749985595824797828741521743 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-859505238415046751362064773401315002985721543970886068181388388139465505887843766561376099049261122040955274979572538251461712148749985595824797828741521743 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G017082P08AtanDown * q11EdgeS005G017082P08AtanH0) + (((-q11EdgeS005G017082P08AtanDown) * q11EdgeS005G017082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P08AtanUp - q11EdgeS005G017082P08AtanDown)) = q11EdgeS005G017082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8dcd911199ee2aad : q11EdgeS005G017082P08AtanShifted.lo = N3.frac (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13c2eca56af759f6 : q11EdgeS005G017082P08AtanShifted.hi = N3.frac (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanShifted_exact : atanS q11EdgeS005G017082P08AtanReduced = q11EdgeS005G017082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082P08AtanReduced q11EdgeS005G017082P08AtanRatio q11EdgeS005G017082P08AtanIndex q11EdgeS005G017082P08AtanSeries q11EdgeS005G017082P08AtanShifted
    q11EdgeS005G017082P08AtanIndex_exact q11EdgeS005G017082P08AtanRatio_exact q11EdgeS005G017082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P08AtanSeries.lo = N3.frac (-859505238432212187203984379870758703044741836765110528583842258537491601954559821314226566162959604980740451547242904654563672697161525495052477468234292913) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bc9c2351eb448e6
  have hBridge9 : q11EdgeS005G017082P08AtanSeries.hi = N3.frac (-859505238415046751362064773401315002985721543970886068181388388139465505887843766561376099049261122040955274979572538251461712148749985595824797828741521743) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b07c6214b3692ee
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-859505238432212187203984379870758703044741836765110528583842258537491601954559821314226566162959604980740451547242904654563672697161525495052477468234292913 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G017082P08AtanSeries.lo) = N3.frac (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-859505238415046751362064773401315002985721543970886068181388388139465505887843766561376099049261122040955274979572538251461712148749985595824797828741521743 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G017082P08AtanSeries.hi) = N3.frac (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082P08AtanShifted.lo = N3.frac (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8dcd911199ee2aad
  have hBridge21 : q11EdgeS005G017082P08AtanShifted.hi = N3.frac (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13c2eca56af759f6
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G017082P08AtanSeries.lo) = q11EdgeS005G017082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G017082P08AtanSeries.hi) = q11EdgeS005G017082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c53e20d592d3e304 : q11EdgeS005G017082P08AtanPositive.lo = N3.frac (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2cd72c6231ebf2c8 : q11EdgeS005G017082P08AtanPositive.hi = N3.frac (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G017082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P08AtanPositive_exact : atanP q11EdgeS005G017082P08AtanMagnitude = q11EdgeS005G017082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082P08AtanMagnitude q11EdgeS005G017082P08AtanReduced q11EdgeS005G017082P08AtanShifted q11EdgeS005G017082P08AtanPositive
    q11EdgeS005G017082P08AtanReduced_exact q11EdgeS005G017082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P08AtanMagnitude = N3.frac (3164300977724097470569) (4645543595675000000000) := by simp only [q11EdgeS005G017082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3164300977724097470569 : Int) * 1 ≤ (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P08AtanShifted.lo = N3.frac (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8dcd911199ee2aad
  have hBridge10 : q11EdgeS005G017082P08AtanShifted.hi = N3.frac (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13c2eca56af759f6
  have hBridge11 : q11EdgeS005G017082P08AtanPositive.lo = N3.frac (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c53e20d592d3e304
  have hBridge12 : q11EdgeS005G017082P08AtanPositive.hi = N3.frac (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cd72c6231ebf2c8
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G017082P08AtanShifted.lo = q11EdgeS005G017082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G017082P08AtanShifted.hi = q11EdgeS005G017082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G017082P08AtanValue_exact : atanI q11EdgeS005G017082P08AtanArgument = q11EdgeS005G017082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082P08AtanArgument q11EdgeS005G017082P08AtanMagnitude q11EdgeS005G017082P08AtanPositive q11EdgeS005G017082P08AtanValue
    q11EdgeS005G017082P08AtanMagnitude_exact q11EdgeS005G017082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P08AtanArgument = N3.frac (-3164300977724097470569) (4645543595675000000000) := by simp only [q11EdgeS005G017082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3164300977724097470569 : Int) * 1 < (0 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P08AtanPositive.lo = N3.frac (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c53e20d592d3e304
  have hBridge10 : q11EdgeS005G017082P08AtanPositive.hi = N3.frac (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cd72c6231ebf2c8
  have hBridge11 : (-q11EdgeS005G017082P08AtanPositive.hi) = N3.frac (-1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-657465064244 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1093355574202163203447818505737053071111770516861380293215588366330365396495892904734047643426790124319572436261130133894928485267513550574425912393876368767389514829135872 rfl
  have hInt14 : (-1076285114172360607690434261496055647082558901119324092305140415523013862804258268031643960209291141255752116251886723794067239408952022667969403372182249569877847198979553 : Int) * 1099511627776 < ((-657465064244 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 706569717944830333353257298628171584791533205843818113062180916822592939185852277452437968253145822443875936377126011107637326757747771814333652123499631232610485170864127 rfl
  have hBridge15 : (rdn (-q11EdgeS005G017082P08AtanPositive.hi)) = N3.frac (-657465064244) 1099511627776 := root129_rdn_cert (-657465064244 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G017082P08AtanPositive.lo) = N3.frac (-1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-657465064242 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1093356689371877781820815638193256886473714261072699811393593483966203525388322736224255544407980781705285686518072926311907792981314392428205861923331710235378492425371647 rfl
  have hInt19 : (-1076285114170723584159398533890157079977507141263995994151993815139119957421403116207516340321781156352287900025766788609947418150761213355697352120904824248885266833680927 : Int) * 1099511627776 ≤ (-657465064242 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 706568602775115754980260166171967769429589461632498594884175799186754810293422445962230067271955165058162686120183218690658019043946929960553702594044289764621507574628352 rfl
  have hBridge20 : (rup (-q11EdgeS005G017082P08AtanPositive.lo)) = N3.frac (-657465064242) 1099511627776 := root129_rup_cert (-657465064242 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G017082P08AtanValue.lo = N3.frac (-164366266061) (274877906944) := by simp only [q11EdgeS005G017082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G017082P08AtanValue.hi = N3.frac (-328732532121) (549755813888) := by simp only [q11EdgeS005G017082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-657465064244 : Int) * 274877906944 = (-164366266061 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G017082P08AtanPositive.hi)) = q11EdgeS005G017082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-657465064242 : Int) * 549755813888 = (-328732532121 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G017082P08AtanPositive.lo)) = q11EdgeS005G017082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G017082P08 : EV := ⟨⟨((-17412833563 : Rat) / 274877906944), ((-34825667121 : Rat) / 549755813888)⟩, ⟨((468524648385 : Rat) / 2199023255552), ((468524648405 : Rat) / 2199023255552)⟩, ⟨((-164366266061 : Rat) / 274877906944), ((-328732532121 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G017082P08AtU_exact : edge q11EdgeS005G017082P08U q11EdgeS005G017082Y = q11EdgeS005G017082P08 := by
  refine q11Edge082_exact q11EdgeS005G017082P08U q11EdgeS005G017082Y q11EdgeS005G017082P08LogArgument q11EdgeS005G017082P08AtanArgument q11EdgeS005G017082P08LogValue q11EdgeS005G017082P08AtanValue q11EdgeS005G017082P08
    q11EdgeS005G017082P08LogArgument_exact q11EdgeS005G017082P08AtanArgument_exact q11EdgeS005G017082P08LogValue_exact q11EdgeS005G017082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P08U = N3.frac (-3164300977724097470569) (4542244663422437845000) := by simp only [q11EdgeS005G017082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-3164300977724097470569 : Int) * 1 < (0 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G017082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082P08LogValue.lo = N3.frac (468524648385) (1099511627776) := by simp only [q11EdgeS005G017082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082P08LogValue.hi = N3.frac (468524648405) (1099511627776) := by simp only [q11EdgeS005G017082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (468524648385 : Int) * (2199023255552 : Int) = (468524648385 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.lo) = N3.frac (468524648385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (468524648405 : Int) * (2199023255552 : Int) = (468524648405 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.hi) = N3.frac (468524648405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082P08AtanValue.lo = N3.frac (-164366266061) (274877906944) := by simp only [q11EdgeS005G017082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082P08AtanValue.hi = N3.frac (-328732532121) (549755813888) := by simp only [q11EdgeS005G017082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((468524648405 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1730498607147 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1730498607147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3164300977724097470569 : Int) * (-1730498607147 : Int) * (9988501647272907764156271165440000 : Int) = (5475818434545440946877320325556643 : Int) * 4542244663422437845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.hi) - (1 : Rat))) = N3.frac (5475818434545440946877320325556643) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (-164366266061 : Int) * (3901758455965979595373543424 : Int) = (-2386158295764661434019296875 : Int) * 908448932684487569 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082P08AtanValue.lo) = N3.frac (-2386158295764661434019296875) (3901758455965979595373543424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5475818434545440946877320325556643 : Int) * 3901758455965979595373543424 + (-2386158295764661434019296875 : Int) * 9988501647272907764156271165440000) * (9988501647272907764156271165440000 : Int) = (-632746802612092324212079674443357 : Int) * 9988501647272907764156271165440000 * 3901758455965979595373543424 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P08AtanValue.lo)) = N3.frac (-632746802612092324212079674443357) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((468524648385 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1730498607167 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1730498607167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3164300977724097470569 : Int) * (-1730498607167 : Int) * (9988501647272907764156271165440000 : Int) = (5475818434608726966431802274968023 : Int) * 4542244663422437845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.lo) - (1 : Rat))) = N3.frac (5475818434608726966431802274968023) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (-328732532121 : Int) * (7803516911931959190747086848 : Int) = (-4772316591514805544302109375 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082P08AtanValue.hi) = N3.frac (-4772316591514805544302109375) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (9988501647272907764156271165440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((5475818434608726966431802274968023 : Int) * 7803516911931959190747086848 + (-4772316591514805544302109375 : Int) * 9988501647272907764156271165440000) * (9988501647272907764156271165440000 : Int) = (-632746802530224130274897725031977 : Int) * 9988501647272907764156271165440000 * 7803516911931959190747086848 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P08AtanValue.hi)) = N3.frac (-632746802530224130274897725031977) (9988501647272907764156271165440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9988501647272907764156271165440000 : Nat) := by decide +kernel
  have hInt79 : (-69651334252 : Int) * 9988501647272907764156271165440000 ≤ (-632746802612092324212079674443357 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-632746802612092324212079674443357 : Int) * 1099511627776 < ((-69651334252 : Int)+1) * 9988501647272907764156271165440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P08AtanValue.lo))) = N3.frac (-69651334252) 1099511627776 := root129_rdn_cert (-69651334252 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (9988501647272907764156271165440000 : Nat) := by decide +kernel
  have hInt83 : ((-69651334242 : Int)-1) * 9988501647272907764156271165440000 < (-632746802530224130274897725031977 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-632746802530224130274897725031977 : Int) * 1099511627776 ≤ (-69651334242 : Int) * 9988501647272907764156271165440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P08AtanValue.hi))) = N3.frac (-69651334242) 1099511627776 := root129_rup_cert (-69651334242 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082P08.g.lo = N3.frac (-17412833563) (274877906944) := by simp only [q11EdgeS005G017082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-69651334252 : Int) * 274877906944 = (-17412833563 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P08AtanValue.lo))) = q11EdgeS005G017082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082P08.g.hi = N3.frac (-34825667121) (549755813888) := by simp only [q11EdgeS005G017082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-69651334242 : Int) * 549755813888 = (-34825667121 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P08AtanValue.hi))) = q11EdgeS005G017082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082P08.l.lo = N3.frac (468524648385) (2199023255552) := by simp only [q11EdgeS005G017082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (468524648385 : Int) * 2199023255552 = (468524648385 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.lo) = q11EdgeS005G017082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082P08.l.hi = N3.frac (468524648405) (2199023255552) := by simp only [q11EdgeS005G017082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (468524648405 : Int) * 2199023255552 = (468524648405 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P08LogValue.hi) = q11EdgeS005G017082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082P08.a.lo = N3.frac (-164366266061) (274877906944) := by simp only [q11EdgeS005G017082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-164366266061 : Int) * 274877906944 = (-164366266061 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082P08AtanValue.lo = q11EdgeS005G017082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082P08.a.hi = N3.frac (-328732532121) (549755813888) := by simp only [q11EdgeS005G017082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-328732532121 : Int) * 549755813888 = (-328732532121 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082P08AtanValue.hi = q11EdgeS005G017082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082P08_exact : edge (q11EdgeS005G017082X - pinnedEdge 8) q11EdgeS005G017082Y = q11EdgeS005G017082P08 := by
  rw [q11EdgeS005G017082P08U_exact]
  exact q11EdgeS005G017082P08AtU_exact

end Li2Lean.P0.Q11Data
end
