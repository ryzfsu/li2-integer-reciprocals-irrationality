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

def q11EdgeS005G017082P00U : Rat := ((1377943685698340374431 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082P00LogArgument : Rat := ((23479804100272934522048768115030429278573761 : Rat) / 20631986582389615662979396202888244025000000)
def q11EdgeS005G017082P00AtanArgument : Rat := ((1377943685698340374431 : Rat) / 4645543595675000000000)
theorem q11EdgeS005G017082P00U_exact : q11EdgeS005G017082X - pinnedEdge 0 = q11EdgeS005G017082P00U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 32 - (8 : Int) * 4542244663422437845000) * (4542244663422437845000 : Int) = (1377943685698340374431 : Int) * 4542244663422437845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X - pinnedEdge 0) = N3.frac (1377943685698340374431) (4542244663422437845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082P00U = N3.frac (1377943685698340374431) (4542244663422437845000) := by simp only [q11EdgeS005G017082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1377943685698340374431 : Int) * 4542244663422437845000 = (1377943685698340374431 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X - pinnedEdge 0) = q11EdgeS005G017082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082P00LogArgument_exact : q11EdgeS005G017082P00U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082P00LogArgument := by
  have hBridge1 : q11EdgeS005G017082P00U = N3.frac (1377943685698340374431) (4542244663422437845000) := by simp only [q11EdgeS005G017082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1377943685698340374431 : Int) * (1377943685698340374431 : Int) * (20631986582389615662979396202888244025000000 : Int) = (1898728800955926643343143115030429278573761 : Int) * 4542244663422437845000 * 4542244663422437845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P00U * q11EdgeS005G017082P00U) = N3.frac (1898728800955926643343143115030429278573761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00U ^ 2) = (q11EdgeS005G017082P00U * q11EdgeS005G017082P00U) := pow_two q11EdgeS005G017082P00U
  have hBridge8 : (q11EdgeS005G017082P00U ^ 2) = N3.frac (1898728800955926643343143115030429278573761) (20631986582389615662979396202888244025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1898728800955926643343143115030429278573761 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 20631986582389615662979396202888244025000000) * (20631986582389615662979396202888244025000000 : Int) = (23479804100272934522048768115030429278573761 : Int) * 20631986582389615662979396202888244025000000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082P00U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (23479804100272934522048768115030429278573761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082P00LogArgument = N3.frac (23479804100272934522048768115030429278573761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23479804100272934522048768115030429278573761 : Int) * 20631986582389615662979396202888244025000000 = (23479804100272934522048768115030429278573761 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082P00U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082P00AtanArgument_exact : q11EdgeS005G017082P00U / q11EdgeS005G017082Y = q11EdgeS005G017082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G017082P00U = N3.frac (1377943685698340374431) (4542244663422437845000) := by simp only [q11EdgeS005G017082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1377943685698340374431 : Int) * 908448932684487569 * (4645543595675000000000 : Int) = (1377943685698340374431 : Int) * 4542244663422437845000 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P00U / q11EdgeS005G017082Y) = N3.frac (1377943685698340374431) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082P00AtanArgument = N3.frac (1377943685698340374431) (4645543595675000000000) := by simp only [q11EdgeS005G017082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1377943685698340374431 : Int) * 4645543595675000000000 = (1377943685698340374431 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P00U / q11EdgeS005G017082Y) = q11EdgeS005G017082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082P00LogK : Int := 0
def q11EdgeS005G017082P00LogDown : Rat := ((1251276386937 : Rat) / 1099511627776)
def q11EdgeS005G017082P00LogUp : Rat := ((625638193469 : Rat) / 549755813888)
def q11EdgeS005G017082P00LogY : Rat := ((151764759161 : Rat) / 2350788014713)
theorem q11EdgeS005G017082P00LogK_exact : logRed q11EdgeS005G017082P00LogArgument = q11EdgeS005G017082P00LogK := by
  have hBridge1 : q11EdgeS005G017082P00LogArgument = N3.frac (23479804100272934522048768115030429278573761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20631986582389615662979396202888244025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (4921428085373617177397828944674468270747841 : Int) * 23479804100272934522048768115030429278573761 + (-5600729085234323776387149904662929481334614 : Int) * 20631986582389615662979396202888244025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082P00LogArgument.num = (23479804100272934522048768115030429278573761 : Int) ∧ q11EdgeS005G017082P00LogArgument.den = (20631986582389615662979396202888244025000000 : Nat) := N3.canonical hInt2 (4921428085373617177397828944674468270747841) (-5600729085234323776387149904662929481334614) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23479804100272934522048768115030429278573761 := by decide +kernel
  have hInt6 : (23479804100272934522048768115030429278573761 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 23479804100272934522048768115030429278573761 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (23479804100272934522048768115030429278573761 : Int) * 1 * (41263973164779231325958792405776488050000000 : Int) = (23479804100272934522048768115030429278573761 : Int) * 20631986582389615662979396202888244025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P00LogArgument / pow2z (1 : Int)) = N3.frac (23479804100272934522048768115030429278573761) (41263973164779231325958792405776488050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (23479804100272934522048768115030429278573761 : Int) * 3 ≤ (4 : Int) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082P00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (41263973164779231325958792405776488050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (23479804100272934522048768115030429278573761 : Int) * 3 < (2 : Int) * 41263973164779231325958792405776488050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G017082P00LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23479804100272934522048768115030429278573761 : Int) - (Nat.log2 20631986582389615662979396202888244025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G017082P00LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G017082P00LogDown_exact : rdn (q11EdgeS005G017082P00LogArgument / pow2z q11EdgeS005G017082P00LogK) = q11EdgeS005G017082P00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P00LogArgument = N3.frac (23479804100272934522048768115030429278573761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23479804100272934522048768115030429278573761 : Int) * 1 * (20631986582389615662979396202888244025000000 : Int) = (23479804100272934522048768115030429278573761 : Int) * 20631986582389615662979396202888244025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P00LogArgument / pow2z q11EdgeS005G017082P00LogK) = N3.frac (23479804100272934522048768115030429278573761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20631986582389615662979396202888244025000000 : Nat) := by decide +kernel
  have hInt17 : (1251276386937 : Int) * 20631986582389615662979396202888244025000000 ≤ (23479804100272934522048768115030429278573761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (23479804100272934522048768115030429278573761 : Int) * 1099511627776 < ((1251276386937 : Int)+1) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082P00LogArgument / pow2z q11EdgeS005G017082P00LogK)) = N3.frac (1251276386937) 1099511627776 := root129_rdn_cert (1251276386937 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P00LogDown = N3.frac (1251276386937) (1099511627776) := by simp only [q11EdgeS005G017082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1251276386937 : Int) * 1099511627776 = (1251276386937 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082P00LogArgument / pow2z q11EdgeS005G017082P00LogK)) = q11EdgeS005G017082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P00LogUp_exact : rup (q11EdgeS005G017082P00LogArgument / pow2z q11EdgeS005G017082P00LogK) = q11EdgeS005G017082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P00LogArgument = N3.frac (23479804100272934522048768115030429278573761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23479804100272934522048768115030429278573761 : Int) * 1 * (20631986582389615662979396202888244025000000 : Int) = (23479804100272934522048768115030429278573761 : Int) * 20631986582389615662979396202888244025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P00LogArgument / pow2z q11EdgeS005G017082P00LogK) = N3.frac (23479804100272934522048768115030429278573761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20631986582389615662979396202888244025000000 : Nat) := by decide +kernel
  have hInt17 : ((1251276386938 : Int)-1) * 20631986582389615662979396202888244025000000 < (23479804100272934522048768115030429278573761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (23479804100272934522048768115030429278573761 : Int) * 1099511627776 ≤ (1251276386938 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082P00LogArgument / pow2z q11EdgeS005G017082P00LogK)) = N3.frac (1251276386938) 1099511627776 := root129_rup_cert (1251276386938 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P00LogUp = N3.frac (625638193469) (549755813888) := by simp only [q11EdgeS005G017082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1251276386938 : Int) * 549755813888 = (625638193469 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082P00LogArgument / pow2z q11EdgeS005G017082P00LogK)) = q11EdgeS005G017082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P00LogY_exact : logCoordinate q11EdgeS005G017082P00LogDown = q11EdgeS005G017082P00LogY := by
  have hBridge1 : q11EdgeS005G017082P00LogDown = N3.frac (1251276386937) (1099511627776) := by simp only [q11EdgeS005G017082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1251276386937 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (151764759161 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082P00LogDown - (1 : Rat)) = N3.frac (151764759161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1251276386937 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2350788014713 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P00LogDown + (1 : Rat)) = N3.frac (2350788014713) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (151764759161 : Int) * 1099511627776 * (2350788014713 : Int) = (151764759161 : Int) * 1099511627776 * (2350788014713 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082P00LogDown - (1 : Rat)) / (q11EdgeS005G017082P00LogDown + (1 : Rat))) = N3.frac (151764759161) (2350788014713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082P00LogDown = ((q11EdgeS005G017082P00LogDown - (1 : Rat)) / (q11EdgeS005G017082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082P00LogDown = N3.frac (151764759161) (2350788014713) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (151764759161 : Int) * 2350788014713 = (151764759161 : Int) * 2350788014713 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082P00LogDown = q11EdgeS005G017082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082P00LogH0 : Rat := ((17883082161863602118814206204263934792398176448706938022586953251958710842543165218762520536869355930307731558848848963422261932 : Rat) / 17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785)
def q11EdgeS005G017082P00LogH1 : Rat := ((1079885372628078076970250610764979751795673578832172161956961713270051404289329979140230102725223068707 : Rat) / 3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265)
def q11EdgeS005G017082P00LogH2 : Rat := ((117303030617128313146937223126858034590082787209894537667230320562228642114912 : Rat) / 584768601964488791490671655942398548851429477197264294752919546375856670252185)
def q11EdgeS005G017082P00LogH3 : Rat := ((3033188628178047051250798258144397228057223675332495 : Rat) / 21163481162292386852768034111051245615792093139207573)
def q11EdgeS005G017082P00LogH4 : Rat := ((60995540070409933950011348 : Rat) / 547094224721710502542764531)
def q11EdgeS005G017082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P00LogP1 : Rat := ((23032542123196333423921 : Rat) / 5526204290118287904472369)
def q11EdgeS005G017082P00LogP2 : Rat := ((530497996656813462842265043461914543095014241 : Rat) / 30538933856121770350314623536870484294072284472161)
def q11EdgeS005G017082P00LogP3 : Rat := ((12218717454269323745934828316620202864396061854525122097359785058961 : Rat) / 168764387291338756562964402869379090577613124732255207720900301984374219409)
def q11EdgeS005G017082P00LogP4 : Rat := ((281428124456892467998688064285644617815332900718591863358884774685630494429041431992806081 : Rat) / 932626481068580502083775301982272740327225598280551567766605935319384898194029686523583594384009921)
def q11EdgeS005G017082P00LogP5 : Rat := ((6482005131205516014123499366206339914237127635853033845349095741085169677180360078256447713924166451123319663601 : Rat) / 5153884460759111786926754919293122837613631048247508679589427116050658985358293595291490527366202891774690453565875966372849)
def q11EdgeS005G017082P00LogP6 : Rat := ((149297056227265823626533631877685790008636213839252147843795033508916957088627445645545274722525165296730725525779183211085570246399521 : Rat) / 28481418417820982406260099781797840509321098217850001367166561526921547883801424559957891725483839292367948967346002430763369432168888055078072309281)
theorem q11EdgeS005G017082P00LogH6_exact : hsum (q11EdgeS005G017082P00LogY ^ 2) 6 0 = q11EdgeS005G017082P00LogH6 := by
  have hBridge1 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge8 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082P00LogH5_exact : hsum (q11EdgeS005G017082P00LogY ^ 2) 5 1 = q11EdgeS005G017082P00LogH5 := by
  have hBridge1 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge8 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23032542123196333423921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5526204290118287904472369 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH6)) = q11EdgeS005G017082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P00LogY ^ 2) 5 0 q11EdgeS005G017082P00LogH6 q11EdgeS005G017082P00LogH5 q11EdgeS005G017082P00LogH6_exact hBridge32
theorem q11EdgeS005G017082P00LogH4_exact : hsum (q11EdgeS005G017082P00LogY ^ 2) 4 2 = q11EdgeS005G017082P00LogH4 := by
  have hBridge1 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge8 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P00LogH4 = N3.frac (60995540070409933950011348) (547094224721710502542764531) := by simp only [q11EdgeS005G017082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (60788247191301166949196059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23032542123196333423921 : Int) * (1 : Int) * (60788247191301166949196059 : Int) = (23032542123196333423921 : Int) * 5526204290118287904472369 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH5) = N3.frac (23032542123196333423921) (60788247191301166949196059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60788247191301166949196059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (547094224721710502542764531 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 60788247191301166949196059 + (23032542123196333423921 : Int) * 9) * (547094224721710502542764531 : Int) = (60995540070409933950011348 : Int) * 9 * 60788247191301166949196059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH5)) = N3.frac (60995540070409933950011348) (547094224721710502542764531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (547094224721710502542764531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (547094224721710502542764531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (60995540070409933950011348 : Int) * 547094224721710502542764531 = (60995540070409933950011348 : Int) * 547094224721710502542764531 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH5)) = q11EdgeS005G017082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P00LogY ^ 2) 4 1 q11EdgeS005G017082P00LogH5 q11EdgeS005G017082P00LogH4 q11EdgeS005G017082P00LogH5_exact hBridge32
theorem q11EdgeS005G017082P00LogH3_exact : hsum (q11EdgeS005G017082P00LogY ^ 2) 3 3 = q11EdgeS005G017082P00LogH3 := by
  have hBridge1 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge8 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P00LogH3 = N3.frac (3033188628178047051250798258144397228057223675332495) (21163481162292386852768034111051245615792093139207573) := by simp only [q11EdgeS005G017082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P00LogH4 = N3.frac (60995540070409933950011348) (547094224721710502542764531) := by simp only [q11EdgeS005G017082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (547094224721710502542764531 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3023354451756055264681147730150177945113156162743939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23032542123196333423921 : Int) * (60995540070409933950011348 : Int) * (3023354451756055264681147730150177945113156162743939 : Int) = (1404882345998826652807218284888468992009644655508 : Int) * 5526204290118287904472369 * 547094224721710502542764531 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH4) = N3.frac (1404882345998826652807218284888468992009644655508) (3023354451756055264681147730150177945113156162743939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3023354451756055264681147730150177945113156162743939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21163481162292386852768034111051245615792093139207573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3023354451756055264681147730150177945113156162743939 + (1404882345998826652807218284888468992009644655508 : Int) * 7) * (21163481162292386852768034111051245615792093139207573 : Int) = (3033188628178047051250798258144397228057223675332495 : Int) * 7 * 3023354451756055264681147730150177945113156162743939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH4)) = N3.frac (3033188628178047051250798258144397228057223675332495) (21163481162292386852768034111051245615792093139207573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21163481162292386852768034111051245615792093139207573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21163481162292386852768034111051245615792093139207573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3033188628178047051250798258144397228057223675332495 : Int) * 21163481162292386852768034111051245615792093139207573 = (3033188628178047051250798258144397228057223675332495 : Int) * 21163481162292386852768034111051245615792093139207573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH4)) = q11EdgeS005G017082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P00LogY ^ 2) 3 2 q11EdgeS005G017082P00LogH4 q11EdgeS005G017082P00LogH3 q11EdgeS005G017082P00LogH4_exact hBridge32
theorem q11EdgeS005G017082P00LogH2_exact : hsum (q11EdgeS005G017082P00LogY ^ 2) 2 4 = q11EdgeS005G017082P00LogH2 := by
  have hBridge1 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge8 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P00LogH2 = N3.frac (117303030617128313146937223126858034590082787209894537667230320562228642114912) (584768601964488791490671655942398548851429477197264294752919546375856670252185) := by simp only [q11EdgeS005G017082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P00LogH3 = N3.frac (3033188628178047051250798258144397228057223675332495) (21163481162292386852768034111051245615792093139207573) := by simp only [q11EdgeS005G017082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21163481162292386852768034111051245615792093139207573 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (116953720392897758298134331188479709770285895439452858950583909275171334050437 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23032542123196333423921 : Int) * (3033188628178047051250798258144397228057223675332495 : Int) * (116953720392897758298134331188479709770285895439452858950583909275171334050437 : Int) = (69862044846110969760578387675664963959378354088335743329282257411461612895 : Int) * 5526204290118287904472369 * 21163481162292386852768034111051245615792093139207573 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH3) = N3.frac (69862044846110969760578387675664963959378354088335743329282257411461612895) (116953720392897758298134331188479709770285895439452858950583909275171334050437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (116953720392897758298134331188479709770285895439452858950583909275171334050437 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (584768601964488791490671655942398548851429477197264294752919546375856670252185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 116953720392897758298134331188479709770285895439452858950583909275171334050437 + (69862044846110969760578387675664963959378354088335743329282257411461612895 : Int) * 5) * (584768601964488791490671655942398548851429477197264294752919546375856670252185 : Int) = (117303030617128313146937223126858034590082787209894537667230320562228642114912 : Int) * 5 * 116953720392897758298134331188479709770285895439452858950583909275171334050437 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH3)) = N3.frac (117303030617128313146937223126858034590082787209894537667230320562228642114912) (584768601964488791490671655942398548851429477197264294752919546375856670252185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (584768601964488791490671655942398548851429477197264294752919546375856670252185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (584768601964488791490671655942398548851429477197264294752919546375856670252185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (117303030617128313146937223126858034590082787209894537667230320562228642114912 : Int) * 584768601964488791490671655942398548851429477197264294752919546375856670252185 = (117303030617128313146937223126858034590082787209894537667230320562228642114912 : Int) * 584768601964488791490671655942398548851429477197264294752919546375856670252185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH3)) = q11EdgeS005G017082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P00LogY ^ 2) 2 3 q11EdgeS005G017082P00LogH3 q11EdgeS005G017082P00LogH2 q11EdgeS005G017082P00LogH3_exact hBridge32
theorem q11EdgeS005G017082P00LogH1_exact : hsum (q11EdgeS005G017082P00LogY ^ 2) 1 5 = q11EdgeS005G017082P00LogH1 := by
  have hBridge1 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge8 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P00LogH1 = N3.frac (1079885372628078076970250610764979751795673578832172161956961713270051404289329979140230102725223068707) (3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265) := by simp only [q11EdgeS005G017082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P00LogH2 = N3.frac (117303030617128313146937223126858034590082787209894537667230320562228642114912) (584768601964488791490671655942398548851429477197264294752919546375856670252185) := by simp only [q11EdgeS005G017082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (584768601964488791490671655942398548851429477197264294752919546375856670252185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23032542123196333423921 : Int) * (117303030617128313146937223126858034590082787209894537667230320562228642114912 : Int) * (3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 : Int) = (2701786993867597063490136975454736717728012818135101186531857976161846875225691205491051211691609952 : Int) * 5526204290118287904472369 * 584768601964488791490671655942398548851429477197264294752919546375856670252185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH2) = N3.frac (2701786993867597063490136975454736717728012818135101186531857976161846875225691205491051211691609952) (3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 + (2701786993867597063490136975454736717728012818135101186531857976161846875225691205491051211691609952 : Int) * 3) * (3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 : Int) = (1079885372628078076970250610764979751795673578832172161956961713270051404289329979140230102725223068707 : Int) * 3 * 3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH2)) = N3.frac (1079885372628078076970250610764979751795673578832172161956961713270051404289329979140230102725223068707) (3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1079885372628078076970250610764979751795673578832172161956961713270051404289329979140230102725223068707 : Int) * 3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 = (1079885372628078076970250610764979751795673578832172161956961713270051404289329979140230102725223068707 : Int) * 3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH2)) = q11EdgeS005G017082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P00LogY ^ 2) 1 4 q11EdgeS005G017082P00LogH2 q11EdgeS005G017082P00LogH1 q11EdgeS005G017082P00LogH2_exact hBridge32
theorem q11EdgeS005G017082P00LogH0_exact : hsum (q11EdgeS005G017082P00LogY ^ 2) 0 6 = q11EdgeS005G017082P00LogH0 := by
  have hBridge1 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge8 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P00LogH0 = N3.frac (17883082161863602118814206204263934792398176448706938022586953251958710842543165218762520536869355930307731558848848963422261932) (17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785) := by simp only [q11EdgeS005G017082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P00LogH1 = N3.frac (1079885372628078076970250610764979751795673578832172161956961713270051404289329979140230102725223068707) (3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265) := by simp only [q11EdgeS005G017082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (23032542123196333423921 : Int) * (1079885372628078076970250610764979751795673578832172161956961713270051404289329979140230102725223068707 : Int) * (17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 : Int) = (24872505333279777113000408913264160066944866529320447809588294843177458276677911077505859545462910308429137243088739940340147 : Int) * 5526204290118287904472369 * 3231550756902631439720281421368575045233836698042111182311289565881668672242312863804217154540594376265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH1) = N3.frac (24872505333279777113000408913264160066944866529320447809588294843177458276677911077505859545462910308429137243088739940340147) (17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 + (24872505333279777113000408913264160066944866529320447809588294843177458276677911077505859545462910308429137243088739940340147 : Int) * 1) * (17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 : Int) = (17883082161863602118814206204263934792398176448706938022586953251958710842543165218762520536869355930307731558848848963422261932 : Int) * 1 * 17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH1)) = N3.frac (17883082161863602118814206204263934792398176448706938022586953251958710842543165218762520536869355930307731558848848963422261932) (17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17883082161863602118814206204263934792398176448706938022586953251958710842543165218762520536869355930307731558848848963422261932 : Int) * 17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 = (17883082161863602118814206204263934792398176448706938022586953251958710842543165218762520536869355930307731558848848963422261932 : Int) * 17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P00LogY ^ 2) * q11EdgeS005G017082P00LogH1)) = q11EdgeS005G017082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P00LogY ^ 2) 0 5 q11EdgeS005G017082P00LogH1 q11EdgeS005G017082P00LogH0 q11EdgeS005G017082P00LogH1_exact hBridge32
theorem q11EdgeS005G017082P00LogP0_exact : (q11EdgeS005G017082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P00LogP0 := by
  have hBridge1 : q11EdgeS005G017082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082P00LogP1_exact : (q11EdgeS005G017082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P00LogP1 := by
  have hBridge1 : q11EdgeS005G017082P00LogP1 = N3.frac (23032542123196333423921) (5526204290118287904472369) := by simp only [q11EdgeS005G017082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge10 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (23032542123196333423921 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 1 * 5526204290118287904472369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P00LogP0 * (q11EdgeS005G017082P00LogY ^ 2)) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23032542123196333423921 : Int) * 5526204290118287904472369 = (23032542123196333423921 : Int) * 5526204290118287904472369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P00LogP0 * (q11EdgeS005G017082P00LogY ^ 2)) = q11EdgeS005G017082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P00LogY ^ 2) 0 q11EdgeS005G017082P00LogP0 q11EdgeS005G017082P00LogP1 q11EdgeS005G017082P00LogP0_exact hBridge19
theorem q11EdgeS005G017082P00LogP2_exact : (q11EdgeS005G017082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P00LogP2 := by
  have hBridge1 : q11EdgeS005G017082P00LogP2 = N3.frac (530497996656813462842265043461914543095014241) (30538933856121770350314623536870484294072284472161) := by simp only [q11EdgeS005G017082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P00LogP1 = N3.frac (23032542123196333423921) (5526204290118287904472369) := by simp only [q11EdgeS005G017082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge10 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge9.trans hBridge8
  have hInt11 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (30538933856121770350314623536870484294072284472161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23032542123196333423921 : Int) * (23032542123196333423921 : Int) * (30538933856121770350314623536870484294072284472161 : Int) = (530497996656813462842265043461914543095014241 : Int) * 5526204290118287904472369 * 5526204290118287904472369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P00LogP1 * (q11EdgeS005G017082P00LogY ^ 2)) = N3.frac (530497996656813462842265043461914543095014241) (30538933856121770350314623536870484294072284472161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30538933856121770350314623536870484294072284472161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (30538933856121770350314623536870484294072284472161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (530497996656813462842265043461914543095014241 : Int) * 30538933856121770350314623536870484294072284472161 = (530497996656813462842265043461914543095014241 : Int) * 30538933856121770350314623536870484294072284472161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P00LogP1 * (q11EdgeS005G017082P00LogY ^ 2)) = q11EdgeS005G017082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P00LogY ^ 2) 1 q11EdgeS005G017082P00LogP1 q11EdgeS005G017082P00LogP2 q11EdgeS005G017082P00LogP1_exact hBridge19
theorem q11EdgeS005G017082P00LogP3_exact : (q11EdgeS005G017082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P00LogP3 := by
  have hBridge1 : q11EdgeS005G017082P00LogP3 = N3.frac (12218717454269323745934828316620202864396061854525122097359785058961) (168764387291338756562964402869379090577613124732255207720900301984374219409) := by simp only [q11EdgeS005G017082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P00LogP2 = N3.frac (530497996656813462842265043461914543095014241) (30538933856121770350314623536870484294072284472161) := by simp only [q11EdgeS005G017082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge10 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge9.trans hBridge8
  have hInt11 : (30538933856121770350314623536870484294072284472161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (168764387291338756562964402869379090577613124732255207720900301984374219409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (530497996656813462842265043461914543095014241 : Int) * (23032542123196333423921 : Int) * (168764387291338756562964402869379090577613124732255207720900301984374219409 : Int) = (12218717454269323745934828316620202864396061854525122097359785058961 : Int) * 30538933856121770350314623536870484294072284472161 * 5526204290118287904472369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P00LogP2 * (q11EdgeS005G017082P00LogY ^ 2)) = N3.frac (12218717454269323745934828316620202864396061854525122097359785058961) (168764387291338756562964402869379090577613124732255207720900301984374219409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168764387291338756562964402869379090577613124732255207720900301984374219409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (168764387291338756562964402869379090577613124732255207720900301984374219409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12218717454269323745934828316620202864396061854525122097359785058961 : Int) * 168764387291338756562964402869379090577613124732255207720900301984374219409 = (12218717454269323745934828316620202864396061854525122097359785058961 : Int) * 168764387291338756562964402869379090577613124732255207720900301984374219409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P00LogP2 * (q11EdgeS005G017082P00LogY ^ 2)) = q11EdgeS005G017082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P00LogY ^ 2) 2 q11EdgeS005G017082P00LogP2 q11EdgeS005G017082P00LogP3 q11EdgeS005G017082P00LogP2_exact hBridge19
theorem q11EdgeS005G017082P00LogP4_exact : (q11EdgeS005G017082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P00LogP4 := by
  have hBridge1 : q11EdgeS005G017082P00LogP4 = N3.frac (281428124456892467998688064285644617815332900718591863358884774685630494429041431992806081) (932626481068580502083775301982272740327225598280551567766605935319384898194029686523583594384009921) := by simp only [q11EdgeS005G017082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P00LogP3 = N3.frac (12218717454269323745934828316620202864396061854525122097359785058961) (168764387291338756562964402869379090577613124732255207720900301984374219409) := by simp only [q11EdgeS005G017082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge10 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge9.trans hBridge8
  have hInt11 : (168764387291338756562964402869379090577613124732255207720900301984374219409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (932626481068580502083775301982272740327225598280551567766605935319384898194029686523583594384009921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12218717454269323745934828316620202864396061854525122097359785058961 : Int) * (23032542123196333423921 : Int) * (932626481068580502083775301982272740327225598280551567766605935319384898194029686523583594384009921 : Int) = (281428124456892467998688064285644617815332900718591863358884774685630494429041431992806081 : Int) * 168764387291338756562964402869379090577613124732255207720900301984374219409 * 5526204290118287904472369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P00LogP3 * (q11EdgeS005G017082P00LogY ^ 2)) = N3.frac (281428124456892467998688064285644617815332900718591863358884774685630494429041431992806081) (932626481068580502083775301982272740327225598280551567766605935319384898194029686523583594384009921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (932626481068580502083775301982272740327225598280551567766605935319384898194029686523583594384009921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (932626481068580502083775301982272740327225598280551567766605935319384898194029686523583594384009921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (281428124456892467998688064285644617815332900718591863358884774685630494429041431992806081 : Int) * 932626481068580502083775301982272740327225598280551567766605935319384898194029686523583594384009921 = (281428124456892467998688064285644617815332900718591863358884774685630494429041431992806081 : Int) * 932626481068580502083775301982272740327225598280551567766605935319384898194029686523583594384009921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P00LogP3 * (q11EdgeS005G017082P00LogY ^ 2)) = q11EdgeS005G017082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P00LogY ^ 2) 3 q11EdgeS005G017082P00LogP3 q11EdgeS005G017082P00LogP4 q11EdgeS005G017082P00LogP3_exact hBridge19
theorem q11EdgeS005G017082P00LogP5_exact : (q11EdgeS005G017082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P00LogP5 := by
  have hBridge1 : q11EdgeS005G017082P00LogP5 = N3.frac (6482005131205516014123499366206339914237127635853033845349095741085169677180360078256447713924166451123319663601) (5153884460759111786926754919293122837613631048247508679589427116050658985358293595291490527366202891774690453565875966372849) := by simp only [q11EdgeS005G017082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P00LogP4 = N3.frac (281428124456892467998688064285644617815332900718591863358884774685630494429041431992806081) (932626481068580502083775301982272740327225598280551567766605935319384898194029686523583594384009921) := by simp only [q11EdgeS005G017082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge10 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge9.trans hBridge8
  have hInt11 : (932626481068580502083775301982272740327225598280551567766605935319384898194029686523583594384009921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5153884460759111786926754919293122837613631048247508679589427116050658985358293595291490527366202891774690453565875966372849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (281428124456892467998688064285644617815332900718591863358884774685630494429041431992806081 : Int) * (23032542123196333423921 : Int) * (5153884460759111786926754919293122837613631048247508679589427116050658985358293595291490527366202891774690453565875966372849 : Int) = (6482005131205516014123499366206339914237127635853033845349095741085169677180360078256447713924166451123319663601 : Int) * 932626481068580502083775301982272740327225598280551567766605935319384898194029686523583594384009921 * 5526204290118287904472369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P00LogP4 * (q11EdgeS005G017082P00LogY ^ 2)) = N3.frac (6482005131205516014123499366206339914237127635853033845349095741085169677180360078256447713924166451123319663601) (5153884460759111786926754919293122837613631048247508679589427116050658985358293595291490527366202891774690453565875966372849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5153884460759111786926754919293122837613631048247508679589427116050658985358293595291490527366202891774690453565875966372849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5153884460759111786926754919293122837613631048247508679589427116050658985358293595291490527366202891774690453565875966372849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6482005131205516014123499366206339914237127635853033845349095741085169677180360078256447713924166451123319663601 : Int) * 5153884460759111786926754919293122837613631048247508679589427116050658985358293595291490527366202891774690453565875966372849 = (6482005131205516014123499366206339914237127635853033845349095741085169677180360078256447713924166451123319663601 : Int) * 5153884460759111786926754919293122837613631048247508679589427116050658985358293595291490527366202891774690453565875966372849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P00LogP4 * (q11EdgeS005G017082P00LogY ^ 2)) = q11EdgeS005G017082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P00LogY ^ 2) 4 q11EdgeS005G017082P00LogP4 q11EdgeS005G017082P00LogP5 q11EdgeS005G017082P00LogP4_exact hBridge19
theorem q11EdgeS005G017082P00LogP6_exact : (q11EdgeS005G017082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P00LogP6 := by
  have hBridge1 : q11EdgeS005G017082P00LogP6 = N3.frac (149297056227265823626533631877685790008636213839252147843795033508916957088627445645545274722525165296730725525779183211085570246399521) (28481418417820982406260099781797840509321098217850001367166561526921547883801424559957891725483839292367948967346002430763369432168888055078072309281) := by simp only [q11EdgeS005G017082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P00LogP5 = N3.frac (6482005131205516014123499366206339914237127635853033845349095741085169677180360078256447713924166451123319663601) (5153884460759111786926754919293122837613631048247508679589427116050658985358293595291490527366202891774690453565875966372849) := by simp only [q11EdgeS005G017082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge10 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge9.trans hBridge8
  have hInt11 : (5153884460759111786926754919293122837613631048247508679589427116050658985358293595291490527366202891774690453565875966372849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (28481418417820982406260099781797840509321098217850001367166561526921547883801424559957891725483839292367948967346002430763369432168888055078072309281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6482005131205516014123499366206339914237127635853033845349095741085169677180360078256447713924166451123319663601 : Int) * (23032542123196333423921 : Int) * (28481418417820982406260099781797840509321098217850001367166561526921547883801424559957891725483839292367948967346002430763369432168888055078072309281 : Int) = (149297056227265823626533631877685790008636213839252147843795033508916957088627445645545274722525165296730725525779183211085570246399521 : Int) * 5153884460759111786926754919293122837613631048247508679589427116050658985358293595291490527366202891774690453565875966372849 * 5526204290118287904472369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P00LogP5 * (q11EdgeS005G017082P00LogY ^ 2)) = N3.frac (149297056227265823626533631877685790008636213839252147843795033508916957088627445645545274722525165296730725525779183211085570246399521) (28481418417820982406260099781797840509321098217850001367166561526921547883801424559957891725483839292367948967346002430763369432168888055078072309281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28481418417820982406260099781797840509321098217850001367166561526921547883801424559957891725483839292367948967346002430763369432168888055078072309281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (28481418417820982406260099781797840509321098217850001367166561526921547883801424559957891725483839292367948967346002430763369432168888055078072309281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (149297056227265823626533631877685790008636213839252147843795033508916957088627445645545274722525165296730725525779183211085570246399521 : Int) * 28481418417820982406260099781797840509321098217850001367166561526921547883801424559957891725483839292367948967346002430763369432168888055078072309281 = (149297056227265823626533631877685790008636213839252147843795033508916957088627445645545274722525165296730725525779183211085570246399521 : Int) * 28481418417820982406260099781797840509321098217850001367166561526921547883801424559957891725483839292367948967346002430763369432168888055078072309281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P00LogP5 * (q11EdgeS005G017082P00LogY ^ 2)) = q11EdgeS005G017082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P00LogY ^ 2) 5 q11EdgeS005G017082P00LogP5 q11EdgeS005G017082P00LogP6 q11EdgeS005G017082P00LogP5_exact hBridge19
def q11EdgeS005G017082P00LogPositive : QI := ⟨((71082345595 : Rat) / 549755813888), ((17770586399 : Rat) / 137438953472)⟩
theorem q11EdgeS005G017082P00LogPositive_exact : logPos q11EdgeS005G017082P00LogArgument q11EdgeS005G017082P00LogK = q11EdgeS005G017082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082P00LogArgument q11EdgeS005G017082P00LogK q11EdgeS005G017082P00LogDown q11EdgeS005G017082P00LogUp q11EdgeS005G017082P00LogY q11EdgeS005G017082P00LogH0 q11EdgeS005G017082P00LogP6 q11EdgeS005G017082P00LogPositive
    q11EdgeS005G017082P00LogDown_exact q11EdgeS005G017082P00LogUp_exact q11EdgeS005G017082P00LogY_exact q11EdgeS005G017082P00LogH0_exact q11EdgeS005G017082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P00LogDown = N3.frac (1251276386937) (1099511627776) := by simp only [q11EdgeS005G017082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P00LogUp = N3.frac (625638193469) (549755813888) := by simp only [q11EdgeS005G017082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P00LogY = N3.frac (151764759161) (2350788014713) := by simp only [q11EdgeS005G017082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082P00LogH0 = N3.frac (17883082161863602118814206204263934792398176448706938022586953251958710842543165218762520536869355930307731558848848963422261932) (17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785) := by simp only [q11EdgeS005G017082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P00LogP6 = N3.frac (149297056227265823626533631877685790008636213839252147843795033508916957088627445645545274722525165296730725525779183211085570246399521) (28481418417820982406260099781797840509321098217850001367166561526921547883801424559957891725483839292367948967346002430763369432168888055078072309281) := by simp only [q11EdgeS005G017082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1251276386937 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2350788014713 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2350788014713 ≤ (151764759161 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G017082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (151764759161 : Int) * (17883082161863602118814206204263934792398176448706938022586953251958710842543165218762520536869355930307731558848848963422261932 : Int) * (41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705 : Int) = (2714021657351604794493767311495508035046517782353590718867662538464279502534602862172125807731294223684339980644934661335844080455838559052 : Int) * 2350788014713 * 17858209656530322341701205795350670632331231582177617574777364957115533384266487307685014677323893019999302421605760223481921785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogH0) = N3.frac (2714021657351604794493767311495508035046517782353590718867662538464279502534602862172125807731294223684339980644934661335844080455838559052) (41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2714021657351604794493767311495508035046517782353590718867662538464279502534602862172125807731294223684339980644934661335844080455838559052 : Int) * (41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705 : Int) = (5428043314703209588987534622991016070093035564707181437735325076928559005069205724344251615462588447368679961289869322671688160911677118104 : Int) * 1 * 41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogH0)) = N3.frac (5428043314703209588987534622991016070093035564707181437735325076928559005069205724344251615462588447368679961289869322671688160911677118104) (41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (28481418417820982406260099781797840509321098217850001367166561526921547883801424559957891725483839292367948967346002430763369432168888055078072309281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (66953777058639660770247481589157829984817553250984487093145816953870471452262517252824651924227164559470793525659007518771093464530890468721721402153741314451353 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (151764759161 : Int) * (149297056227265823626533631877685790008636213839252147843795033508916957088627445645545274722525165296730725525779183211085570246399521 : Int) * (66953777058639660770247481589157829984817553250984487093145816953870471452262517252824651924227164559470793525659007518771093464530890468721721402153741314451353 : Int) = (22658031781777273004207180251183616130692695103376997385865518708728706738504516020450796790785612813020053660088672836897696193807170731950761881 : Int) * 2350788014713 * 28481418417820982406260099781797840509321098217850001367166561526921547883801424559957891725483839292367948967346002430763369432168888055078072309281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogP6) = N3.frac (22658031781777273004207180251183616130692695103376997385865518708728706738504516020450796790785612813020053660088672836897696193807170731950761881) (66953777058639660770247481589157829984817553250984487093145816953870471452262517252824651924227164559470793525659007518771093464530890468721721402153741314451353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2350788014713 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (151764759161 : Int) * (151764759161 : Int) * (5526204290118287904472369 : Int) = (23032542123196333423921 : Int) * 2350788014713 * 2350788014713 := by decide +kernel
  have hBridge36 : (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) = N3.frac (23032542123196333423921) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G017082P00LogY ^ 2) = (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogY) := pow_two q11EdgeS005G017082P00LogY
  have hBridge38 : (q11EdgeS005G017082P00LogY ^ 2) = N3.frac (23032542123196333423921) (5526204290118287904472369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5526204290118287904472369 - (23032542123196333423921 : Int) * 1) * (5526204290118287904472369 : Int) = (5503171747995091571048448 : Int) * 1 * 5526204290118287904472369 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G017082P00LogY ^ 2)) = N3.frac (5503171747995091571048448) (5526204290118287904472369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (66953777058639660770247481589157829984817553250984487093145816953870471452262517252824651924227164559470793525659007518771093464530890468721721402153741314451353 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5526204290118287904472369 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (66674721922518877684832529864268935669921561188411954795004292436603388299849664874639498807241525793029254363841877017053671109726914457184261395500869905022976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5503171747995091571048448 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (22658031781777273004207180251183616130692695103376997385865518708728706738504516020450796790785612813020053660088672836897696193807170731950761881 : Int) * 5526204290118287904472369 * (66674721922518877684832529864268935669921561188411954795004292436603388299849664874639498807241525793029254363841877017053671109726914457184261395500869905022976 : Int) = (22658031781777273004207180251183616130692695103376997385865518708728706738504516020450796790785612813020053660088672836897696193807170731950761881 : Int) * 66953777058639660770247481589157829984817553250984487093145816953870471452262517252824651924227164559470793525659007518771093464530890468721721402153741314451353 * (5503171747995091571048448 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogP6) / ((1 : Rat) - (q11EdgeS005G017082P00LogY ^ 2))) = N3.frac (22658031781777273004207180251183616130692695103376997385865518708728706738504516020450796790785612813020053660088672836897696193807170731950761881) (66674721922518877684832529864268935669921561188411954795004292436603388299849664874639498807241525793029254363841877017053671109726914457184261395500869905022976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (66674721922518877684832529864268935669921561188411954795004292436603388299849664874639498807241525793029254363841877017053671109726914457184261395500869905022976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (33337360961259438842416264932134467834960780594205977397502146218301694149924832437319749403620762896514627181920938508526835554863457228592130697750434952511488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (22658031781777273004207180251183616130692695103376997385865518708728706738504516020450796790785612813020053660088672836897696193807170731950761881 : Int) * (33337360961259438842416264932134467834960780594205977397502146218301694149924832437319749403620762896514627181920938508526835554863457228592130697750434952511488 : Int) = (22658031781777273004207180251183616130692695103376997385865518708728706738504516020450796790785612813020053660088672836897696193807170731950761881 : Int) * 1 * 66674721922518877684832529864268935669921561188411954795004292436603388299849664874639498807241525793029254363841877017053671109726914457184261395500869905022976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogP6) / ((1 : Rat) - (q11EdgeS005G017082P00LogY ^ 2)))) = N3.frac (22658031781777273004207180251183616130692695103376997385865518708728706738504516020450796790785612813020053660088672836897696193807170731950761881) (33337360961259438842416264932134467834960780594205977397502146218301694149924832437319749403620762896514627181920938508526835554863457228592130697750434952511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G017082P00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G017082P00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G017082P00LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G017082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((625638193469 : Int) * 1099511627776 - (1251276386937 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G017082P00LogUp - q11EdgeS005G017082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1251276386937 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1251276386937 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1251276386937 : Int) = (1 : Int) * 1099511627776 * (1251276386937 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G017082P00LogUp - q11EdgeS005G017082P00LogDown) / q11EdgeS005G017082P00LogDown) = N3.frac (1) (1251276386937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (33337360961259438842416264932134467834960780594205977397502146218301694149924832437319749403620762896514627181920938508526835554863457228592130697750434952511488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((5428043314703209588987534622991016070093035564707181437735325076928559005069205724344251615462588447368679961289869322671688160911677118104 : Int) * 33337360961259438842416264932134467834960780594205977397502146218301694149924832437319749403620762896514627181920938508526835554863457228592130697750434952511488 - (22658031781777273004207180251183616130692695103376997385865518708728706738504516020450796790785612813020053660088672836897696193807170731950761881 : Int) * 41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705) * (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) = (4978575769394695971653746204514191390262685876032126523096337157253163374227761316075300911735718419801523540573858391475211581144569875985031907952256402603677877 : Int) * 41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705 * 33337360961259438842416264932134467834960780594205977397502146218301694149924832437319749403620762896514627181920938508526835554863457228592130697750434952511488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogP6) / ((1 : Rat) - (q11EdgeS005G017082P00LogY ^ 2))))) = N3.frac (4978575769394695971653746204514191390262685876032126523096337157253163374227761316075300911735718419801523540573858391475211581144569875985031907952256402603677877) (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G017082P00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((4978575769394695971653746204514191390262685876032126523096337157253163374227761316075300911735718419801523540573858391475211581144569875985031907952256402603677877 : Int) * 1 + (0 : Int) * 38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640) * (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) = (4978575769394695971653746204514191390262685876032126523096337157253163374227761316075300911735718419801523540573858391475211581144569875985031907952256402603677877 : Int) * 38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogP6) / ((1 : Rat) - (q11EdgeS005G017082P00LogY ^ 2))))) + ((q11EdgeS005G017082P00LogK : Rat) * L2.lo)) = N3.frac (4978575769394695971653746204514191390262685876032126523096337157253163374227761316075300911735718419801523540573858391475211581144569875985031907952256402603677877) (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (33337360961259438842416264932134467834960780594205977397502146218301694149924832437319749403620762896514627181920938508526835554863457228592130697750434952511488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((5428043314703209588987534622991016070093035564707181437735325076928559005069205724344251615462588447368679961289869322671688160911677118104 : Int) * 33337360961259438842416264932134467834960780594205977397502146218301694149924832437319749403620762896514627181920938508526835554863457228592130697750434952511488 + (22658031781777273004207180251183616130692695103376997385865518708728706738504516020450796790785612813020053660088672836897696193807170731950761881 : Int) * 41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705) * (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) = (4978575769394748311707162110014831108849066110185388423222025958117124723575978479387866857167725661142110255339456467799166385978823109663239602516647208863622987 : Int) * 41980865224803442073533726782690653181431088242093567531955019590507081107373889847771068041246500772164558144331498393324170117206095222705 * 33337360961259438842416264932134467834960780594205977397502146218301694149924832437319749403620762896514627181920938508526835554863457228592130697750434952511488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogP6) / ((1 : Rat) - (q11EdgeS005G017082P00LogY ^ 2))))) = N3.frac (4978575769394748311707162110014831108849066110185388423222025958117124723575978479387866857167725661142110255339456467799166385978823109663239602516647208863622987) (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1251276386937 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((4978575769394748311707162110014831108849066110185388423222025958117124723575978479387866857167725661142110255339456467799166385978823109663239602516647208863622987 : Int) * 1251276386937 + (1 : Int) * 38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640) * (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) = (4978575769425520611346341113190776970597914008519105735815516219983230621233026752524948938676501453053729583320834263956639535142685100981382009492370696719525707 : Int) * 38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 * 1251276386937 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogP6) / ((1 : Rat) - (q11EdgeS005G017082P00LogY ^ 2))))) + ((q11EdgeS005G017082P00LogUp - q11EdgeS005G017082P00LogDown) / q11EdgeS005G017082P00LogDown)) = N3.frac (4978575769425520611346341113190776970597914008519105735815516219983230621233026752524948938676501453053729583320834263956639535142685100981382009492370696719525707) (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G017082P00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((4978575769425520611346341113190776970597914008519105735815516219983230621233026752524948938676501453053729583320834263956639535142685100981382009492370696719525707 : Int) * 1 + (0 : Int) * 38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640) * (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Int) = (4978575769425520611346341113190776970597914008519105735815516219983230621233026752524948938676501453053729583320834263956639535142685100981382009492370696719525707 : Int) * 38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogP6) / ((1 : Rat) - (q11EdgeS005G017082P00LogY ^ 2))))) + ((q11EdgeS005G017082P00LogUp - q11EdgeS005G017082P00LogDown) / q11EdgeS005G017082P00LogDown)) + ((q11EdgeS005G017082P00LogK : Rat) * L2.hi)) = N3.frac (4978575769425520611346341113190776970597914008519105735815516219983230621233026752524948938676501453053729583320834263956639535142685100981382009492370696719525707) (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Nat) := by decide +kernel
  have hInt113 : (142164691190 : Int) * 38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 ≤ (4978575769394695971653746204514191390262685876032126523096337157253163374227761316075300911735718419801523540573858391475211581144569875985031907952256402603677877 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (4978575769394695971653746204514191390262685876032126523096337157253163374227761316075300911735718419801523540573858391475211581144569875985031907952256402603677877 : Int) * 1099511627776 < ((142164691190 : Int)+1) * 38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogP6) / ((1 : Rat) - (q11EdgeS005G017082P00LogY ^ 2))))) + ((q11EdgeS005G017082P00LogK : Rat) * L2.lo))) = N3.frac (142164691190) 1099511627776 := root129_rdn_cert (142164691190 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 : Nat) := by decide +kernel
  have hInt117 : ((142164691192 : Int)-1) * 38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 < (4978575769425520611346341113190776970597914008519105735815516219983230621233026752524948938676501453053729583320834263956639535142685100981382009492370696719525707 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (4978575769425520611346341113190776970597914008519105735815516219983230621233026752524948938676501453053729583320834263956639535142685100981382009492370696719525707 : Int) * 1099511627776 ≤ (142164691192 : Int) * 38504651910254651862990785996615310349379701586307903894114978882138456743163181465104310561181981145474394395118683977348495065867293099023910955901752370150768640 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogP6) / ((1 : Rat) - (q11EdgeS005G017082P00LogY ^ 2))))) + ((q11EdgeS005G017082P00LogUp - q11EdgeS005G017082P00LogDown) / q11EdgeS005G017082P00LogDown)) + ((q11EdgeS005G017082P00LogK : Rat) * L2.hi))) = N3.frac (142164691192) 1099511627776 := root129_rup_cert (142164691192 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G017082P00LogPositive.lo = N3.frac (71082345595) (549755813888) := by simp only [q11EdgeS005G017082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G017082P00LogPositive.hi = N3.frac (17770586399) (137438953472) := by simp only [q11EdgeS005G017082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (142164691190 : Int) * 549755813888 = (71082345595 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogP6) / ((1 : Rat) - (q11EdgeS005G017082P00LogY ^ 2))))) + ((q11EdgeS005G017082P00LogK : Rat) * L2.lo))) = q11EdgeS005G017082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (142164691192 : Int) * 137438953472 = (17770586399 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P00LogY * q11EdgeS005G017082P00LogP6) / ((1 : Rat) - (q11EdgeS005G017082P00LogY ^ 2))))) + ((q11EdgeS005G017082P00LogUp - q11EdgeS005G017082P00LogDown) / q11EdgeS005G017082P00LogDown)) + ((q11EdgeS005G017082P00LogK : Rat) * L2.hi))) = q11EdgeS005G017082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G017082P00LogValue : QI := ⟨((71082345595 : Rat) / 549755813888), ((17770586399 : Rat) / 137438953472)⟩
theorem q11EdgeS005G017082P00LogValue_exact : logI q11EdgeS005G017082P00LogArgument = q11EdgeS005G017082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082P00LogArgument q11EdgeS005G017082P00LogK q11EdgeS005G017082P00LogPositive q11EdgeS005G017082P00LogValue q11EdgeS005G017082P00LogK_exact q11EdgeS005G017082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P00LogArgument = N3.frac (23479804100272934522048768115030429278573761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20631986582389615662979396202888244025000000 < (23479804100272934522048768115030429278573761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P00LogPositive.lo = N3.frac (71082345595) (549755813888) := by simp only [q11EdgeS005G017082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082P00LogPositive.hi = N3.frac (17770586399) (137438953472) := by simp only [q11EdgeS005G017082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082P00LogValue.lo = N3.frac (71082345595) (549755813888) := by simp only [q11EdgeS005G017082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082P00LogValue.hi = N3.frac (17770586399) (137438953472) := by simp only [q11EdgeS005G017082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (71082345595 : Int) * 549755813888 = (71082345595 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082P00LogPositive.lo = q11EdgeS005G017082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (17770586399 : Int) * 137438953472 = (17770586399 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082P00LogPositive.hi = q11EdgeS005G017082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082P00AtanMagnitude : Rat := ((1377943685698340374431 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082P00AtanReduced : Rat := ((1377943685698340374431 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082P00AtanRatio : Rat := ((866231147118361497724 : Rat) / 19960118068398340374431)
def q11EdgeS005G017082P00AtanDown : Rat := ((47716712663 : Rat) / 1099511627776)
def q11EdgeS005G017082P00AtanUp : Rat := ((5964589083 : Rat) / 137438953472)
def q11EdgeS005G017082P00AtanIndex : Nat := 1
theorem q11EdgeS005G017082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082P00AtanArgument = q11EdgeS005G017082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082P00AtanArgument = N3.frac (1377943685698340374431) (4645543595675000000000) := by simp only [q11EdgeS005G017082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4645543595675000000000 ≤ (1377943685698340374431 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G017082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082P00AtanMagnitude = N3.frac (1377943685698340374431) (4645543595675000000000) := by simp only [q11EdgeS005G017082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1377943685698340374431 : Int) * 4645543595675000000000 = (1377943685698340374431 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P00AtanArgument = q11EdgeS005G017082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082P00AtanMagnitude = q11EdgeS005G017082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G017082P00AtanMagnitude = N3.frac (1377943685698340374431) (4645543595675000000000) := by simp only [q11EdgeS005G017082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1377943685698340374431 : Int) * 1 ≤ (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082P00AtanReduced = N3.frac (1377943685698340374431) (4645543595675000000000) := by simp only [q11EdgeS005G017082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1377943685698340374431 : Int) * 4645543595675000000000 = (1377943685698340374431 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P00AtanMagnitude = q11EdgeS005G017082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082P00AtanIndex_exact : atIdx q11EdgeS005G017082P00AtanReduced = q11EdgeS005G017082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G017082P00AtanReduced = N3.frac (1377943685698340374431) (4645543595675000000000) := by simp only [q11EdgeS005G017082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 4645543595675000000000 ≤ (1377943685698340374431 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (1377943685698340374431 : Int) * 8 < (3 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G017082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G017082P00AtanIndex]
theorem q11EdgeS005G017082P00AtanRatio_exact : (q11EdgeS005G017082P00AtanReduced - (q11EdgeS005G017082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082P00AtanReduced * ((q11EdgeS005G017082P00AtanIndex : Rat) / 4)) = q11EdgeS005G017082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G017082P00AtanReduced = N3.frac (1377943685698340374431) (4645543595675000000000) := by simp only [q11EdgeS005G017082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G017082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G017082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G017082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1377943685698340374431 : Int) * 4 - (1 : Int) * 4645543595675000000000) * (4645543595675000000000 : Int) = (216557786779590374431 : Int) * 4645543595675000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082P00AtanReduced - ((q11EdgeS005G017082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (216557786779590374431) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18582174382700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1377943685698340374431 : Int) * (1 : Int) * (18582174382700000000000 : Int) = (1377943685698340374431 : Int) * 4645543595675000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P00AtanReduced * ((q11EdgeS005G017082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1377943685698340374431) (18582174382700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18582174382700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18582174382700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 18582174382700000000000 + (1377943685698340374431 : Int) * 1) * (18582174382700000000000 : Int) = (19960118068398340374431 : Int) * 1 * 18582174382700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082P00AtanReduced * ((q11EdgeS005G017082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19960118068398340374431) (18582174382700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (18582174382700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19960118068398340374431 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19960118068398340374431 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (216557786779590374431 : Int) * 18582174382700000000000 * (19960118068398340374431 : Int) = (866231147118361497724 : Int) * 4645543595675000000000 * (19960118068398340374431 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082P00AtanReduced - ((q11EdgeS005G017082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P00AtanReduced * ((q11EdgeS005G017082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (866231147118361497724) (19960118068398340374431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082P00AtanRatio = N3.frac (866231147118361497724) (19960118068398340374431) := by simp only [q11EdgeS005G017082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (19960118068398340374431 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (19960118068398340374431 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (866231147118361497724 : Int) * 19960118068398340374431 = (866231147118361497724 : Int) * 19960118068398340374431 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082P00AtanReduced - ((q11EdgeS005G017082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P00AtanReduced * ((q11EdgeS005G017082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082P00AtanDown_exact : rdn q11EdgeS005G017082P00AtanRatio = q11EdgeS005G017082P00AtanDown := by
  have hBridge1 : q11EdgeS005G017082P00AtanRatio = N3.frac (866231147118361497724) (19960118068398340374431) := by simp only [q11EdgeS005G017082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (19960118068398340374431 : Nat) := by decide +kernel
  have hInt3 : (47716712663 : Int) * 19960118068398340374431 ≤ (866231147118361497724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (866231147118361497724 : Int) * 1099511627776 < ((47716712663 : Int)+1) * 19960118068398340374431 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082P00AtanRatio) = N3.frac (47716712663) 1099511627776 := root129_rdn_cert (47716712663 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (47716712663 : Int) * 1099511627776 = (47716712663 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082P00AtanRatio) = q11EdgeS005G017082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082P00AtanUp_exact : rup q11EdgeS005G017082P00AtanRatio = q11EdgeS005G017082P00AtanUp := by
  have hBridge1 : q11EdgeS005G017082P00AtanRatio = N3.frac (866231147118361497724) (19960118068398340374431) := by simp only [q11EdgeS005G017082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (19960118068398340374431 : Nat) := by decide +kernel
  have hInt3 : ((47716712664 : Int)-1) * 19960118068398340374431 < (866231147118361497724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (866231147118361497724 : Int) * 1099511627776 ≤ (47716712664 : Int) * 19960118068398340374431 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082P00AtanRatio) = N3.frac (47716712664) 1099511627776 := root129_rup_cert (47716712664 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P00AtanUp = N3.frac (5964589083) (137438953472) := by simp only [q11EdgeS005G017082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (47716712664 : Int) * 137438953472 = (5964589083 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082P00AtanRatio) = q11EdgeS005G017082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082P00AtanH0 : Rat := ((8941884944180829043691711380567096675884735767554744820590068289084320337583399685503957233400589280836367096320506259443413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G017082P00AtanH1 : Rat := ((2464280896935714223353442988073541695786095395377116904974722690342462520812459006559314655950501883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G017082P00AtanH2 : Rat := ((1222780228109235271321020891786871978041397186726060241973880013284336617013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G017082P00AtanH3 : Rat := ((144477039681573230045088034623821857086490545704479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G017082P00AtanH4 : Rat := ((13277692053754651180803815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G017082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P00AtanP1 : Rat := ((2276884667363304551569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G017082P00AtanP2 : Rat := ((5184203788474106014969523982236752180361761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G017082P00AtanP3 : Rat := ((11803834118463448144630477643980309914912426506495899588300153009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G017082P00AtanP4 : Rat := ((26875968920429273341661958379967513230828724686307793328820393045410651810908831021121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G017082P00AtanP5 : Rat := ((61193481555458117366200903526913214747813994048532903681399255171645970485839343796502588688177361272688849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G017082P00AtanP6 : Rat := ((139330499896201767967240845216063511111983790823868582767990898599853388998127585946581984272484273032210774359090212412811754081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G017082P00AtanH6_exact : hsum (-q11EdgeS005G017082P00AtanDown ^ 2) 6 0 = q11EdgeS005G017082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge8 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (-2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082P00AtanH5_exact : hsum (-q11EdgeS005G017082P00AtanDown ^ 2) 5 1 = q11EdgeS005G017082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge8 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (-2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2276884667363304551569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH6)) = q11EdgeS005G017082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P00AtanDown ^ 2) 5 0 q11EdgeS005G017082P00AtanH6 q11EdgeS005G017082P00AtanH5 q11EdgeS005G017082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d7aa84bd0797a208 : q11EdgeS005G017082P00AtanH4 = N3.frac (13277692053754651180803815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanH4_exact : hsum (-q11EdgeS005G017082P00AtanDown ^ 2) 4 2 = q11EdgeS005G017082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge8 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (-2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P00AtanH4 = N3.frac (13277692053754651180803815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d7aa84bd0797a208
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2276884667363304551569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2276884667363304551569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH5) = N3.frac (-2276884667363304551569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2276884667363304551569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13277692053754651180803815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH5)) = N3.frac (13277692053754651180803815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13277692053754651180803815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13277692053754651180803815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH5)) = q11EdgeS005G017082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P00AtanDown ^ 2) 4 1 q11EdgeS005G017082P00AtanH5 q11EdgeS005G017082P00AtanH4 q11EdgeS005G017082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e90bf7dcc4b5ac60 : q11EdgeS005G017082P00AtanH3 = N3.frac (144477039681573230045088034623821857086490545704479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanH3_exact : hsum (-q11EdgeS005G017082P00AtanDown ^ 2) 3 3 = q11EdgeS005G017082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge8 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (-2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P00AtanH3 = N3.frac (144477039681573230045088034623821857086490545704479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e90bf7dcc4b5ac60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P00AtanH4 = N3.frac (13277692053754651180803815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d7aa84bd0797a208
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2276884667363304551569 : Int) * (13277692053754651180803815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-30231773455165551010966259298594551349539435735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH4) = N3.frac (-30231773455165551010966259298594551349539435735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-30231773455165551010966259298594551349539435735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144477039681573230045088034623821857086490545704479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH4)) = N3.frac (144477039681573230045088034623821857086490545704479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144477039681573230045088034623821857086490545704479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144477039681573230045088034623821857086490545704479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH4)) = q11EdgeS005G017082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P00AtanDown ^ 2) 3 2 q11EdgeS005G017082P00AtanH4 q11EdgeS005G017082P00AtanH3 q11EdgeS005G017082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b8e2c44c0ad944a4 : q11EdgeS005G017082P00AtanH2 = N3.frac (1222780228109235271321020891786871978041397186726060241973880013284336617013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanH2_exact : hsum (-q11EdgeS005G017082P00AtanDown ^ 2) 2 4 = q11EdgeS005G017082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge8 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (-2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P00AtanH2 = N3.frac (1222780228109235271321020891786871978041397186726060241973880013284336617013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8e2c44c0ad944a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P00AtanH3 = N3.frac (144477039681573230045088034623821857086490545704479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e90bf7dcc4b5ac60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2276884667363304551569 : Int) * (144477039681573230045088034623821857086490545704479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-328957556437013816040855245594110685409830761748739200878616842289777551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH3) = N3.frac (-328957556437013816040855245594110685409830761748739200878616842289777551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-328957556437013816040855245594110685409830761748739200878616842289777551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222780228109235271321020891786871978041397186726060241973880013284336617013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH3)) = N3.frac (1222780228109235271321020891786871978041397186726060241973880013284336617013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222780228109235271321020891786871978041397186726060241973880013284336617013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222780228109235271321020891786871978041397186726060241973880013284336617013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH3)) = q11EdgeS005G017082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P00AtanDown ^ 2) 2 3 q11EdgeS005G017082P00AtanH3 q11EdgeS005G017082P00AtanH2 q11EdgeS005G017082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_60046c406044acc5 : q11EdgeS005G017082P00AtanH1 = N3.frac (2464280896935714223353442988073541695786095395377116904974722690342462520812459006559314655950501883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanH1_exact : hsum (-q11EdgeS005G017082P00AtanDown ^ 2) 1 5 = q11EdgeS005G017082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge8 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (-2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P00AtanH1 = N3.frac (2464280896935714223353442988073541695786095395377116904974722690342462520812459006559314655950501883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60046c406044acc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P00AtanH2 = N3.frac (1222780228109235271321020891786871978041397186726060241973880013284336617013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8e2c44c0ad944a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2276884667363304551569 : Int) * (1222780228109235271321020891786871978041397186726060241973880013284336617013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2784129552936921812807082552290996580028327944817044314110366692201262464180828717206554461243397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH2) = N3.frac (-2784129552936921812807082552290996580028327944817044314110366692201262464180828717206554461243397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2784129552936921812807082552290996580028327944817044314110366692201262464180828717206554461243397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464280896935714223353442988073541695786095395377116904974722690342462520812459006559314655950501883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH2)) = N3.frac (2464280896935714223353442988073541695786095395377116904974722690342462520812459006559314655950501883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464280896935714223353442988073541695786095395377116904974722690342462520812459006559314655950501883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464280896935714223353442988073541695786095395377116904974722690342462520812459006559314655950501883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH2)) = q11EdgeS005G017082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P00AtanDown ^ 2) 1 4 q11EdgeS005G017082P00AtanH2 q11EdgeS005G017082P00AtanH1 q11EdgeS005G017082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_732c4dec9b058463 : q11EdgeS005G017082P00AtanH0 = N3.frac (8941884944180829043691711380567096675884735767554744820590068289084320337583399685503957233400589280836367096320506259443413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanH0_exact : hsum (-q11EdgeS005G017082P00AtanDown ^ 2) 0 6 = q11EdgeS005G017082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge8 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (-2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P00AtanH0 = N3.frac (8941884944180829043691711380567096675884735767554744820590068289084320337583399685503957233400589280836367096320506259443413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_732c4dec9b058463
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P00AtanH1 = N3.frac (2464280896935714223353442988073541695786095395377116904974722690342462520812459006559314655950501883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60046c406044acc5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2276884667363304551569 : Int) * (2464280896935714223353442988073541695786095395377116904974722690342462520812459006559314655950501883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5610883390309219466048550423339468667694804598514651368166381329023672704955053887763915715088305089037394565063805104427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH1) = N3.frac (-5610883390309219466048550423339468667694804598514651368166381329023672704955053887763915715088305089037394565063805104427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5610883390309219466048550423339468667694804598514651368166381329023672704955053887763915715088305089037394565063805104427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941884944180829043691711380567096675884735767554744820590068289084320337583399685503957233400589280836367096320506259443413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH1)) = N3.frac (8941884944180829043691711380567096675884735767554744820590068289084320337583399685503957233400589280836367096320506259443413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941884944180829043691711380567096675884735767554744820590068289084320337583399685503957233400589280836367096320506259443413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941884944180829043691711380567096675884735767554744820590068289084320337583399685503957233400589280836367096320506259443413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P00AtanDown ^ 2)) * q11EdgeS005G017082P00AtanH1)) = q11EdgeS005G017082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P00AtanDown ^ 2) 0 5 q11EdgeS005G017082P00AtanH1 q11EdgeS005G017082P00AtanH0 q11EdgeS005G017082P00AtanH1_exact hBridge33
theorem q11EdgeS005G017082P00AtanP0_exact : (q11EdgeS005G017082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G017082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6b923de1e3f27de6 : q11EdgeS005G017082P00AtanP1 = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanP1_exact : (q11EdgeS005G017082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G017082P00AtanP1 = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6b923de1e3f27de6
  have hBridge2 : q11EdgeS005G017082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge10 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2276884667363304551569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P00AtanP0 * (q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2276884667363304551569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2276884667363304551569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P00AtanP0 * (q11EdgeS005G017082P00AtanDown ^ 2)) = q11EdgeS005G017082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P00AtanDown ^ 2) 0 q11EdgeS005G017082P00AtanP0 q11EdgeS005G017082P00AtanP1 q11EdgeS005G017082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_524cf4a00233c16b : q11EdgeS005G017082P00AtanP2 = N3.frac (5184203788474106014969523982236752180361761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanP2_exact : (q11EdgeS005G017082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G017082P00AtanP2 = N3.frac (5184203788474106014969523982236752180361761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_524cf4a00233c16b
  have hBridge2 : q11EdgeS005G017082P00AtanP1 = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6b923de1e3f27de6
  have hBridge3 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge10 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2276884667363304551569 : Int) * (2276884667363304551569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5184203788474106014969523982236752180361761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P00AtanP1 * (q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (5184203788474106014969523982236752180361761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5184203788474106014969523982236752180361761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5184203788474106014969523982236752180361761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P00AtanP1 * (q11EdgeS005G017082P00AtanDown ^ 2)) = q11EdgeS005G017082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P00AtanDown ^ 2) 1 q11EdgeS005G017082P00AtanP1 q11EdgeS005G017082P00AtanP2 q11EdgeS005G017082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d3294c88fed140f2 : q11EdgeS005G017082P00AtanP3 = N3.frac (11803834118463448144630477643980309914912426506495899588300153009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanP3_exact : (q11EdgeS005G017082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G017082P00AtanP3 = N3.frac (11803834118463448144630477643980309914912426506495899588300153009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3294c88fed140f2
  have hBridge2 : q11EdgeS005G017082P00AtanP2 = N3.frac (5184203788474106014969523982236752180361761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_524cf4a00233c16b
  have hBridge3 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge10 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5184203788474106014969523982236752180361761 : Int) * (2276884667363304551569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11803834118463448144630477643980309914912426506495899588300153009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P00AtanP2 * (q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (11803834118463448144630477643980309914912426506495899588300153009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11803834118463448144630477643980309914912426506495899588300153009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11803834118463448144630477643980309914912426506495899588300153009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P00AtanP2 * (q11EdgeS005G017082P00AtanDown ^ 2)) = q11EdgeS005G017082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P00AtanDown ^ 2) 2 q11EdgeS005G017082P00AtanP2 q11EdgeS005G017082P00AtanP3 q11EdgeS005G017082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_263ef70d675c613e : q11EdgeS005G017082P00AtanP4 = N3.frac (26875968920429273341661958379967513230828724686307793328820393045410651810908831021121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanP4_exact : (q11EdgeS005G017082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G017082P00AtanP4 = N3.frac (26875968920429273341661958379967513230828724686307793328820393045410651810908831021121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_263ef70d675c613e
  have hBridge2 : q11EdgeS005G017082P00AtanP3 = N3.frac (11803834118463448144630477643980309914912426506495899588300153009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3294c88fed140f2
  have hBridge3 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge10 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11803834118463448144630477643980309914912426506495899588300153009 : Int) * (2276884667363304551569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (26875968920429273341661958379967513230828724686307793328820393045410651810908831021121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P00AtanP3 * (q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (26875968920429273341661958379967513230828724686307793328820393045410651810908831021121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26875968920429273341661958379967513230828724686307793328820393045410651810908831021121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (26875968920429273341661958379967513230828724686307793328820393045410651810908831021121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P00AtanP3 * (q11EdgeS005G017082P00AtanDown ^ 2)) = q11EdgeS005G017082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P00AtanDown ^ 2) 3 q11EdgeS005G017082P00AtanP3 q11EdgeS005G017082P00AtanP4 q11EdgeS005G017082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f0f8790909df01cf : q11EdgeS005G017082P00AtanP5 = N3.frac (61193481555458117366200903526913214747813994048532903681399255171645970485839343796502588688177361272688849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanP5_exact : (q11EdgeS005G017082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G017082P00AtanP5 = N3.frac (61193481555458117366200903526913214747813994048532903681399255171645970485839343796502588688177361272688849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f0f8790909df01cf
  have hBridge2 : q11EdgeS005G017082P00AtanP4 = N3.frac (26875968920429273341661958379967513230828724686307793328820393045410651810908831021121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_263ef70d675c613e
  have hBridge3 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge10 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26875968920429273341661958379967513230828724686307793328820393045410651810908831021121 : Int) * (2276884667363304551569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (61193481555458117366200903526913214747813994048532903681399255171645970485839343796502588688177361272688849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P00AtanP4 * (q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (61193481555458117366200903526913214747813994048532903681399255171645970485839343796502588688177361272688849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61193481555458117366200903526913214747813994048532903681399255171645970485839343796502588688177361272688849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (61193481555458117366200903526913214747813994048532903681399255171645970485839343796502588688177361272688849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P00AtanP4 * (q11EdgeS005G017082P00AtanDown ^ 2)) = q11EdgeS005G017082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P00AtanDown ^ 2) 4 q11EdgeS005G017082P00AtanP4 q11EdgeS005G017082P00AtanP5 q11EdgeS005G017082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_da43721075eeabc9 : q11EdgeS005G017082P00AtanP6 = N3.frac (139330499896201767967240845216063511111983790823868582767990898599853388998127585946581984272484273032210774359090212412811754081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanP6_exact : (q11EdgeS005G017082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G017082P00AtanP6 = N3.frac (139330499896201767967240845216063511111983790823868582767990898599853388998127585946581984272484273032210774359090212412811754081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_da43721075eeabc9
  have hBridge2 : q11EdgeS005G017082P00AtanP5 = N3.frac (61193481555458117366200903526913214747813994048532903681399255171645970485839343796502588688177361272688849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f0f8790909df01cf
  have hBridge3 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47716712663 : Int) * (47716712663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2276884667363304551569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P00AtanDown ^ 2) = (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanDown) := pow_two q11EdgeS005G017082P00AtanDown
  have hBridge10 : (q11EdgeS005G017082P00AtanDown ^ 2) = N3.frac (2276884667363304551569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61193481555458117366200903526913214747813994048532903681399255171645970485839343796502588688177361272688849 : Int) * (2276884667363304551569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (139330499896201767967240845216063511111983790823868582767990898599853388998127585946581984272484273032210774359090212412811754081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P00AtanP5 * (q11EdgeS005G017082P00AtanDown ^ 2)) = N3.frac (139330499896201767967240845216063511111983790823868582767990898599853388998127585946581984272484273032210774359090212412811754081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139330499896201767967240845216063511111983790823868582767990898599853388998127585946581984272484273032210774359090212412811754081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (139330499896201767967240845216063511111983790823868582767990898599853388998127585946581984272484273032210774359090212412811754081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P00AtanP5 * (q11EdgeS005G017082P00AtanDown ^ 2)) = q11EdgeS005G017082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P00AtanDown ^ 2) 5 q11EdgeS005G017082P00AtanP5 q11EdgeS005G017082P00AtanP6 q11EdgeS005G017082P00AtanP5_exact hBridge19
def q11EdgeS005G017082P00AtanSeries : QI := ⟨((6705676517238833279446613312204119188758875152706781478479446593712053666876736541814998860765934820939663581127861580039612637652162694825968166431047614608977 : Rat) / (45045 * 2 ^ 520)), ((6705676517379452488968963643429436070031331355027900813823596686408814509794917884648561318004660892286502191751199857660554356736357188129018364329885225568687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G017082P00AtanShifted : QI := ⟨((4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G017082P00AtanPositive : QI := ⟨((4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G017082P00AtanValue : QI := ⟨((39630459833 : Rat) / 137438953472), ((158521839333 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_12319c816391fba7 : q11EdgeS005G017082P00AtanSeries.lo = N3.frac (6705676517238833279446613312204119188758875152706781478479446593712053666876736541814998860765934820939663581127861580039612637652162694825968166431047614608977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2719f48ef539ec11 : q11EdgeS005G017082P00AtanSeries.hi = N3.frac (6705676517379452488968963643429436070031331355027900813823596686408814509794917884648561318004660892286502191751199857660554356736357188129018364329885225568687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanSeries_exact : atser q11EdgeS005G017082P00AtanRatio = q11EdgeS005G017082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082P00AtanRatio q11EdgeS005G017082P00AtanDown q11EdgeS005G017082P00AtanUp q11EdgeS005G017082P00AtanH0 q11EdgeS005G017082P00AtanP6 q11EdgeS005G017082P00AtanSeries
    q11EdgeS005G017082P00AtanDown_exact q11EdgeS005G017082P00AtanUp_exact q11EdgeS005G017082P00AtanH0_exact q11EdgeS005G017082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P00AtanDown = N3.frac (47716712663) (1099511627776) := by simp only [q11EdgeS005G017082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P00AtanUp = N3.frac (5964589083) (137438953472) := by simp only [q11EdgeS005G017082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P00AtanH0 = N3.frac (8941884944180829043691711380567096675884735767554744820590068289084320337583399685503957233400589280836367096320506259443413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_732c4dec9b058463
  have hBridge7 : q11EdgeS005G017082P00AtanP6 = N3.frac (139330499896201767967240845216063511111983790823868582767990898599853388998127585946581984272484273032210774359090212412811754081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_da43721075eeabc9
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47716712663 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G017082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47716712663 : Int) * (8941884944180829043691711380567096675884735767554744820590068289084320337583399685503957233400589280836367096320506259443413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (426677354547082413390962464701247194075334377928088516726383774661784532927114242591876893655616345088546741055913241736554268429038819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanH0) = N3.frac (426677354547082413390962464701247194075334377928088516726383774661784532927114242591876893655616345088546741055913241736554268429038819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47716712663 : Int) * (139330499896201767967240845216063511111983790823868582767990898599853388998127585946581984272484273032210774359090212412811754081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6648393428739211087165429008092160711689438162656033206013254902288373176750419463626889410502517153464441263745435647797774409392094627703 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanP6) = N3.frac (6648393428739211087165429008092160711689438162656033206013254902288373176750419463626889410502517153464441263745435647797774409392094627703) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6648393428739211087165429008092160711689438162656033206013254902288373176750419463626889410502517153464441263745435647797774409392094627703 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6648393428739211087165429008092160711689438162656033206013254902288373176750419463626889410502517153464441263745435647797774409392094627703 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanP6) / (13 : Rat)) = N3.frac (6648393428739211087165429008092160711689438162656033206013254902288373176750419463626889410502517153464441263745435647797774409392094627703) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((426677354547082413390962464701247194075334377928088516726383774661784532927114242591876893655616345088546741055913241736554268429038819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6648393428739211087165429008092160711689438162656033206013254902288373176750419463626889410502517153464441263745435647797774409392094627703 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6705676517238833279446613312204119188758875152706781478479446593712053666876736541814998860765934820939663581127861580039612637652162694825968166431047614608977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanH0) - ((q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanP6) / (13 : Rat))) = N3.frac (6705676517238833279446613312204119188758875152706781478479446593712053666876736541814998860765934820939663581127861580039612637652162694825968166431047614608977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((426677354547082413390962464701247194075334377928088516726383774661784532927114242591876893655616345088546741055913241736554268429038819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6648393428739211087165429008092160711689438162656033206013254902288373176750419463626889410502517153464441263745435647797774409392094627703 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6705676517238833325519979773366852022815298178785455210487253060918363784548593014673424975646341703874007195910305453548190595408031734064544823518263384590767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanH0) + ((q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanP6) / (13 : Rat))) = N3.frac (6705676517238833325519979773366852022815298178785455210487253060918363784548593014673424975646341703874007195910305453548190595408031734064544823518263384590767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((5964589083 : Int) * 1099511627776 - (47716712663 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G017082P00AtanUp - q11EdgeS005G017082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6705676517238833325519979773366852022815298178785455210487253060918363784548593014673424975646341703874007195910305453548190595408031734064544823518263384590767 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6705676517379452488968963643429436070031331355027900813823596686408814509794917884648561318004660892286502191751199857660554356736357188129018364329885225568687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanH0) + ((q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P00AtanUp - q11EdgeS005G017082P00AtanDown)) = N3.frac (6705676517379452488968963643429436070031331355027900813823596686408814509794917884648561318004660892286502191751199857660554356736357188129018364329885225568687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G017082P00AtanSeries.lo = N3.frac (6705676517238833279446613312204119188758875152706781478479446593712053666876736541814998860765934820939663581127861580039612637652162694825968166431047614608977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12319c816391fba7
  have hBridge52 : q11EdgeS005G017082P00AtanSeries.hi = N3.frac (6705676517379452488968963643429436070031331355027900813823596686408814509794917884648561318004660892286502191751199857660554356736357188129018364329885225568687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2719f48ef539ec11
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6705676517238833279446613312204119188758875152706781478479446593712053666876736541814998860765934820939663581127861580039612637652162694825968166431047614608977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6705676517238833279446613312204119188758875152706781478479446593712053666876736541814998860765934820939663581127861580039612637652162694825968166431047614608977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanH0) - ((q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanP6) / (13 : Rat))) = q11EdgeS005G017082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6705676517379452488968963643429436070031331355027900813823596686408814509794917884648561318004660892286502191751199857660554356736357188129018364329885225568687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6705676517379452488968963643429436070031331355027900813823596686408814509794917884648561318004660892286502191751199857660554356736357188129018364329885225568687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanH0) + ((q11EdgeS005G017082P00AtanDown * q11EdgeS005G017082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P00AtanUp - q11EdgeS005G017082P00AtanDown)) = q11EdgeS005G017082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f0862c84368a1a28 : q11EdgeS005G017082P00AtanShifted.lo = N3.frac (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1b2af020a888697 : q11EdgeS005G017082P00AtanShifted.hi = N3.frac (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanShifted_exact : atanS q11EdgeS005G017082P00AtanReduced = q11EdgeS005G017082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082P00AtanReduced q11EdgeS005G017082P00AtanRatio q11EdgeS005G017082P00AtanIndex q11EdgeS005G017082P00AtanSeries q11EdgeS005G017082P00AtanShifted
    q11EdgeS005G017082P00AtanIndex_exact q11EdgeS005G017082P00AtanRatio_exact q11EdgeS005G017082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P00AtanSeries.lo = N3.frac (6705676517238833279446613312204119188758875152706781478479446593712053666876736541814998860765934820939663581127861580039612637652162694825968166431047614608977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12319c816391fba7
  have hBridge9 : q11EdgeS005G017082P00AtanSeries.hi = N3.frac (6705676517379452488968963643429436070031331355027900813823596686408814509794917884648561318004660892286502191751199857660554356736357188129018364329885225568687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2719f48ef539ec11
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6705676517238833279446613312204119188758875152706781478479446593712053666876736541814998860765934820939663581127861580039612637652162694825968166431047614608977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G017082P00AtanSeries.lo) = N3.frac (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6705676517379452488968963643429436070031331355027900813823596686408814509794917884648561318004660892286502191751199857660554356736357188129018364329885225568687 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G017082P00AtanSeries.hi) = N3.frac (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082P00AtanShifted.lo = N3.frac (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0862c84368a1a28
  have hBridge21 : q11EdgeS005G017082P00AtanShifted.hi = N3.frac (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1b2af020a888697
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G017082P00AtanSeries.lo) = q11EdgeS005G017082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G017082P00AtanSeries.hi) = q11EdgeS005G017082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bbe6d2fc8f68c0d2 : q11EdgeS005G017082P00AtanPositive.lo = N3.frac (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01610d443105cad4 : q11EdgeS005G017082P00AtanPositive.hi = N3.frac (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P00AtanPositive_exact : atanP q11EdgeS005G017082P00AtanMagnitude = q11EdgeS005G017082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082P00AtanMagnitude q11EdgeS005G017082P00AtanReduced q11EdgeS005G017082P00AtanShifted q11EdgeS005G017082P00AtanPositive
    q11EdgeS005G017082P00AtanReduced_exact q11EdgeS005G017082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P00AtanMagnitude = N3.frac (1377943685698340374431) (4645543595675000000000) := by simp only [q11EdgeS005G017082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1377943685698340374431 : Int) * 1 ≤ (1 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P00AtanShifted.lo = N3.frac (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0862c84368a1a28
  have hBridge10 : q11EdgeS005G017082P00AtanShifted.hi = N3.frac (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1b2af020a888697
  have hBridge11 : q11EdgeS005G017082P00AtanPositive.lo = N3.frac (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbe6d2fc8f68c0d2
  have hBridge12 : q11EdgeS005G017082P00AtanPositive.hi = N3.frac (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01610d443105cad4
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G017082P00AtanShifted.lo = q11EdgeS005G017082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G017082P00AtanShifted.hi = q11EdgeS005G017082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G017082P00AtanValue_exact : atanI q11EdgeS005G017082P00AtanArgument = q11EdgeS005G017082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082P00AtanArgument q11EdgeS005G017082P00AtanMagnitude q11EdgeS005G017082P00AtanPositive q11EdgeS005G017082P00AtanValue
    q11EdgeS005G017082P00AtanMagnitude_exact q11EdgeS005G017082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P00AtanArgument = N3.frac (1377943685698340374431) (4645543595675000000000) := by simp only [q11EdgeS005G017082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4645543595675000000000 ≤ (1377943685698340374431 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G017082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P00AtanPositive.lo = N3.frac (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbe6d2fc8f68c0d2
  have hBridge10 : q11EdgeS005G017082P00AtanPositive.hi = N3.frac (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01610d443105cad4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (317043678664 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1366605087393441439757524414104210850178486317196018539463011593078403665126985233806506037487843131011775953410038998588943054245698138408967520363661670916075137647062810624 rfl
  have hInt13 : (4251710593274418737331981532392466554282852087493159344999574847828926106886727128060649913792213374959696936616529502580535513642759003368959375336317596632829355402387659649 : Int) * 1099511627776 < ((317043678664 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13378382905874729613716888575255709530981377779204966804764474374510631020777871298665184093394192144874393115242555341272076077865242614599750832162682521083924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G017082P00AtanPositive.lo) = N3.frac (317043678664) 1099511627776 := root129_rdn_cert (317043678664 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((317043678666 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1366609950960643977806623804651107082120033491823467026220968945950626516454723228905806184427462185311324849874013048888668218440660431712562359524826945527606546583789764607 rfl
  have hInt17 : (4251710593287829230212952977650216130458905699612427828430060745445476174319546012848455018041678696330269914601619138243557939430763282367652112710459752011194623833514566783 : Int) * 1099511627776 ≤ (317043678666 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13378378042307527075667789184708813299039830604577518318006517021638408169450133303565883946454573090574844218778581290972350913670280321296155993001517246472393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G017082P00AtanPositive.hi) = N3.frac (317043678666) 1099511627776 := root129_rup_cert (317043678666 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G017082P00AtanValue.lo = N3.frac (39630459833) (137438953472) := by simp only [q11EdgeS005G017082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G017082P00AtanValue.hi = N3.frac (158521839333) (549755813888) := by simp only [q11EdgeS005G017082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (317043678664 : Int) * 137438953472 = (39630459833 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G017082P00AtanPositive.lo) = q11EdgeS005G017082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (317043678666 : Int) * 549755813888 = (158521839333 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G017082P00AtanPositive.hi) = q11EdgeS005G017082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G017082P00 : EV := ⟨⟨((1533454259 : Rat) / 137438953472), ((12267634075 : Rat) / 1099511627776)⟩, ⟨((71082345595 : Rat) / 1099511627776), ((17770586399 : Rat) / 274877906944)⟩, ⟨((39630459833 : Rat) / 137438953472), ((158521839333 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G017082P00AtU_exact : edge q11EdgeS005G017082P00U q11EdgeS005G017082Y = q11EdgeS005G017082P00 := by
  refine q11Edge082_exact q11EdgeS005G017082P00U q11EdgeS005G017082Y q11EdgeS005G017082P00LogArgument q11EdgeS005G017082P00AtanArgument q11EdgeS005G017082P00LogValue q11EdgeS005G017082P00AtanValue q11EdgeS005G017082P00
    q11EdgeS005G017082P00LogArgument_exact q11EdgeS005G017082P00AtanArgument_exact q11EdgeS005G017082P00LogValue_exact q11EdgeS005G017082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P00U = N3.frac (1377943685698340374431) (4542244663422437845000) := by simp only [q11EdgeS005G017082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 4542244663422437845000 ≤ (1377943685698340374431 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G017082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082P00LogValue.lo = N3.frac (71082345595) (549755813888) := by simp only [q11EdgeS005G017082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082P00LogValue.hi = N3.frac (17770586399) (137438953472) := by simp only [q11EdgeS005G017082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (71082345595 : Int) * (1099511627776 : Int) = (71082345595 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.lo) = N3.frac (71082345595) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (17770586399 : Int) * (274877906944 : Int) = (17770586399 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.hi) = N3.frac (17770586399) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082P00AtanValue.lo = N3.frac (39630459833) (137438953472) := by simp only [q11EdgeS005G017082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082P00AtanValue.hi = N3.frac (158521839333) (549755813888) := by simp only [q11EdgeS005G017082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((71082345595 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1028429282181 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.lo) - (1 : Rat)) = N3.frac (-1028429282181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1377943685698340374431 : Int) * (-1028429282181 : Int) * (4994250823636453882078135582720000 : Int) = (-1417117635568585666979084096314011 : Int) * 4542244663422437845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1417117635568585666979084096314011) (4994250823636453882078135582720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1950879227982989797686771712 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (39630459833 : Int) * (1950879227982989797686771712 : Int) = (575328215221401500069609375 : Int) * 908448932684487569 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082P00AtanValue.lo) = N3.frac (575328215221401500069609375) (1950879227982989797686771712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1950879227982989797686771712 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1417117635568585666979084096314011 : Int) * 1950879227982989797686771712 + (575328215221401500069609375 : Int) * 4994250823636453882078135582720000) * (4994250823636453882078135582720000 : Int) = (55722595398202173199115903685989 : Int) * 4994250823636453882078135582720000 * 1950879227982989797686771712 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P00AtanValue.lo)) = N3.frac (55722595398202173199115903685989) (4994250823636453882078135582720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((17770586399 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-257107320545 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.hi) - (1 : Rat)) = N3.frac (-257107320545) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (249712541181822694103906779136000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1377943685698340374431 : Int) * (-257107320545 : Int) * (249712541181822694103906779136000 : Int) = (-70855881778360386164669287796979 : Int) * 4542244663422437845000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.hi) - (1 : Rat))) = N3.frac (-70855881778360386164669287796979) (249712541181822694103906779136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (158521839333 : Int) * (7803516911931959190747086848 : Int) = (2301312860900123324014921875 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082P00AtanValue.hi) = N3.frac (2301312860900123324014921875) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (249712541181822694103906779136000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (249712541181822694103906779136000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-70855881778360386164669287796979 : Int) * 7803516911931959190747086848 + (2301312860900123324014921875 : Int) * 249712541181822694103906779136000) * (249712541181822694103906779136000 : Int) = (2786129770443560203808212203021 : Int) * 249712541181822694103906779136000 * 7803516911931959190747086848 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P00AtanValue.hi)) = N3.frac (2786129770443560203808212203021) (249712541181822694103906779136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4994250823636453882078135582720000 : Nat) := by decide +kernel
  have hInt79 : (12267634072 : Int) * 4994250823636453882078135582720000 ≤ (55722595398202173199115903685989 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (55722595398202173199115903685989 : Int) * 1099511627776 < ((12267634072 : Int)+1) * 4994250823636453882078135582720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P00AtanValue.lo))) = N3.frac (12267634072) 1099511627776 := root129_rdn_cert (12267634072 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (249712541181822694103906779136000 : Nat) := by decide +kernel
  have hInt83 : ((12267634075 : Int)-1) * 249712541181822694103906779136000 < (2786129770443560203808212203021 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2786129770443560203808212203021 : Int) * 1099511627776 ≤ (12267634075 : Int) * 249712541181822694103906779136000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P00AtanValue.hi))) = N3.frac (12267634075) 1099511627776 := root129_rup_cert (12267634075 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082P00.g.lo = N3.frac (1533454259) (137438953472) := by simp only [q11EdgeS005G017082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (12267634072 : Int) * 137438953472 = (1533454259 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P00AtanValue.lo))) = q11EdgeS005G017082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082P00.g.hi = N3.frac (12267634075) (1099511627776) := by simp only [q11EdgeS005G017082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12267634075 : Int) * 1099511627776 = (12267634075 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P00AtanValue.hi))) = q11EdgeS005G017082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082P00.l.lo = N3.frac (71082345595) (1099511627776) := by simp only [q11EdgeS005G017082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (71082345595 : Int) * 1099511627776 = (71082345595 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.lo) = q11EdgeS005G017082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082P00.l.hi = N3.frac (17770586399) (274877906944) := by simp only [q11EdgeS005G017082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (17770586399 : Int) * 274877906944 = (17770586399 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P00LogValue.hi) = q11EdgeS005G017082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082P00.a.lo = N3.frac (39630459833) (137438953472) := by simp only [q11EdgeS005G017082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (39630459833 : Int) * 137438953472 = (39630459833 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082P00AtanValue.lo = q11EdgeS005G017082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082P00.a.hi = N3.frac (158521839333) (549755813888) := by simp only [q11EdgeS005G017082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (158521839333 : Int) * 549755813888 = (158521839333 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082P00AtanValue.hi = q11EdgeS005G017082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082P00_exact : edge (q11EdgeS005G017082X - pinnedEdge 0) q11EdgeS005G017082Y = q11EdgeS005G017082P00 := by
  rw [q11EdgeS005G017082P00U_exact]
  exact q11EdgeS005G017082P00AtU_exact

end Li2Lean.P0.Q11Data
end
