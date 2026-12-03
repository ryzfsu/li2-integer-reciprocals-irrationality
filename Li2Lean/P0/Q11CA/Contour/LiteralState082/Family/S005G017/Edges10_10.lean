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

def q11EdgeS005G017082F01U : Rat := ((9326871846687606603181 : Rat) / 4542244663422437845000)
def q11EdgeS005G017082F01LogArgument : Rat := ((108571613743850892931843553724990113199318761 : Rat) / 20631986582389615662979396202888244025000000)
def q11EdgeS005G017082F01AtanArgument : Rat := ((9326871846687606603181 : Rat) / 4645543595675000000000)
theorem q11EdgeS005G017082F01U_exact : q11EdgeS005G017082X + frequencyEdge 1 = q11EdgeS005G017082F01U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 2 + (3 : Int) * 4542244663422437845000) * (4542244663422437845000 : Int) = (9326871846687606603181 : Int) * 4542244663422437845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X + frequencyEdge 1) = N3.frac (9326871846687606603181) (4542244663422437845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082F01U = N3.frac (9326871846687606603181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9326871846687606603181 : Int) * 4542244663422437845000 = (9326871846687606603181 : Int) * 4542244663422437845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X + frequencyEdge 1) = q11EdgeS005G017082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082F01LogArgument_exact : q11EdgeS005G017082F01U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082F01LogArgument := by
  have hBridge1 : q11EdgeS005G017082F01U = N3.frac (9326871846687606603181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9326871846687606603181 : Int) * (9326871846687606603181 : Int) * (20631986582389615662979396202888244025000000 : Int) = (86990538444533885053137928724990113199318761 : Int) * 4542244663422437845000 * 4542244663422437845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F01U * q11EdgeS005G017082F01U) = N3.frac (86990538444533885053137928724990113199318761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01U ^ 2) = (q11EdgeS005G017082F01U * q11EdgeS005G017082F01U) := pow_two q11EdgeS005G017082F01U
  have hBridge8 : (q11EdgeS005G017082F01U ^ 2) = N3.frac (86990538444533885053137928724990113199318761) (20631986582389615662979396202888244025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((86990538444533885053137928724990113199318761 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 20631986582389615662979396202888244025000000) * (20631986582389615662979396202888244025000000 : Int) = (108571613743850892931843553724990113199318761 : Int) * 20631986582389615662979396202888244025000000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082F01U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (108571613743850892931843553724990113199318761) (20631986582389615662979396202888244025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082F01LogArgument = N3.frac (108571613743850892931843553724990113199318761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (108571613743850892931843553724990113199318761 : Int) * 20631986582389615662979396202888244025000000 = (108571613743850892931843553724990113199318761 : Int) * 20631986582389615662979396202888244025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082F01U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082F01AtanArgument_exact : q11EdgeS005G017082F01U / q11EdgeS005G017082Y = q11EdgeS005G017082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G017082F01U = N3.frac (9326871846687606603181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (9326871846687606603181 : Int) * 908448932684487569 * (4645543595675000000000 : Int) = (9326871846687606603181 : Int) * 4542244663422437845000 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F01U / q11EdgeS005G017082Y) = N3.frac (9326871846687606603181) (4645543595675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082F01AtanArgument = N3.frac (9326871846687606603181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9326871846687606603181 : Int) * 4645543595675000000000 = (9326871846687606603181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082F01U / q11EdgeS005G017082Y) = q11EdgeS005G017082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082F01LogK : Int := 2
def q11EdgeS005G017082F01LogDown : Rat := ((361622205165 : Rat) / 274877906944)
def q11EdgeS005G017082F01LogUp : Rat := ((1446488820661 : Rat) / 1099511627776)
def q11EdgeS005G017082F01LogY : Rat := ((86744298221 : Rat) / 636500112109)
theorem q11EdgeS005G017082F01LogK_exact : logRed q11EdgeS005G017082F01LogArgument = q11EdgeS005G017082F01LogK := by
  have hBridge1 : q11EdgeS005G017082F01LogArgument = N3.frac (108571613743850892931843553724990113199318761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20631986582389615662979396202888244025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (4462179624024149546353923707782074121402841 : Int) * 108571613743850892931843553724990113199318761 + (-23481308533262940029266366446283284933626994 : Int) * 20631986582389615662979396202888244025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082F01LogArgument.num = (108571613743850892931843553724990113199318761 : Int) ∧ q11EdgeS005G017082F01LogArgument.den = (20631986582389615662979396202888244025000000 : Nat) := N3.canonical hInt2 (4462179624024149546353923707782074121402841) (-23481308533262940029266366446283284933626994) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 108571613743850892931843553724990113199318761 := by decide +kernel
  have hInt6 : (108571613743850892931843553724990113199318761 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 108571613743850892931843553724990113199318761 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 20631986582389615662979396202888244025000000 := by decide +kernel
  have hInt9 : (20631986582389615662979396202888244025000000 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 20631986582389615662979396202888244025000000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (165055892659116925303835169623105952200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (108571613743850892931843553724990113199318761 : Int) * 1 * (165055892659116925303835169623105952200000000 : Int) = (108571613743850892931843553724990113199318761 : Int) * 20631986582389615662979396202888244025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082F01LogArgument / pow2z (3 : Int)) = N3.frac (108571613743850892931843553724990113199318761) (165055892659116925303835169623105952200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (165055892659116925303835169623105952200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (108571613743850892931843553724990113199318761 : Int) * 3 ≤ (4 : Int) * 165055892659116925303835169623105952200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (165055892659116925303835169623105952200000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (108571613743850892931843553724990113199318761 : Int) * 3 < (2 : Int) * 165055892659116925303835169623105952200000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G017082F01LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 143 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 108571613743850892931843553724990113199318761 : Int) - (Nat.log2 20631986582389615662979396202888244025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G017082F01LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS005G017082F01LogDown_exact : rdn (q11EdgeS005G017082F01LogArgument / pow2z q11EdgeS005G017082F01LogK) = q11EdgeS005G017082F01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G017082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G017082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F01LogArgument = N3.frac (108571613743850892931843553724990113199318761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (82527946329558462651917584811552976100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (108571613743850892931843553724990113199318761 : Int) * 1 * (82527946329558462651917584811552976100000000 : Int) = (108571613743850892931843553724990113199318761 : Int) * 20631986582389615662979396202888244025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F01LogArgument / pow2z q11EdgeS005G017082F01LogK) = N3.frac (108571613743850892931843553724990113199318761) (82527946329558462651917584811552976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (82527946329558462651917584811552976100000000 : Nat) := by decide +kernel
  have hInt17 : (1446488820660 : Int) * 82527946329558462651917584811552976100000000 ≤ (108571613743850892931843553724990113199318761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (108571613743850892931843553724990113199318761 : Int) * 1099511627776 < ((1446488820660 : Int)+1) * 82527946329558462651917584811552976100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082F01LogArgument / pow2z q11EdgeS005G017082F01LogK)) = N3.frac (1446488820660) 1099511627776 := root129_rdn_cert (1446488820660 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082F01LogDown = N3.frac (361622205165) (274877906944) := by simp only [q11EdgeS005G017082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1446488820660 : Int) * 274877906944 = (361622205165 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082F01LogArgument / pow2z q11EdgeS005G017082F01LogK)) = q11EdgeS005G017082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082F01LogUp_exact : rup (q11EdgeS005G017082F01LogArgument / pow2z q11EdgeS005G017082F01LogK) = q11EdgeS005G017082F01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G017082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G017082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F01LogArgument = N3.frac (108571613743850892931843553724990113199318761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20631986582389615662979396202888244025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (82527946329558462651917584811552976100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (108571613743850892931843553724990113199318761 : Int) * 1 * (82527946329558462651917584811552976100000000 : Int) = (108571613743850892931843553724990113199318761 : Int) * 20631986582389615662979396202888244025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F01LogArgument / pow2z q11EdgeS005G017082F01LogK) = N3.frac (108571613743850892931843553724990113199318761) (82527946329558462651917584811552976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (82527946329558462651917584811552976100000000 : Nat) := by decide +kernel
  have hInt17 : ((1446488820661 : Int)-1) * 82527946329558462651917584811552976100000000 < (108571613743850892931843553724990113199318761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (108571613743850892931843553724990113199318761 : Int) * 1099511627776 ≤ (1446488820661 : Int) * 82527946329558462651917584811552976100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082F01LogArgument / pow2z q11EdgeS005G017082F01LogK)) = N3.frac (1446488820661) 1099511627776 := root129_rup_cert (1446488820661 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082F01LogUp = N3.frac (1446488820661) (1099511627776) := by simp only [q11EdgeS005G017082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1446488820661 : Int) * 1099511627776 = (1446488820661 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082F01LogArgument / pow2z q11EdgeS005G017082F01LogK)) = q11EdgeS005G017082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082F01LogY_exact : logCoordinate q11EdgeS005G017082F01LogDown = q11EdgeS005G017082F01LogY := by
  have hBridge1 : q11EdgeS005G017082F01LogDown = N3.frac (361622205165) (274877906944) := by simp only [q11EdgeS005G017082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((361622205165 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (86744298221 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082F01LogDown - (1 : Rat)) = N3.frac (86744298221) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((361622205165 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (636500112109 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082F01LogDown + (1 : Rat)) = N3.frac (636500112109) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (86744298221 : Int) * 274877906944 * (636500112109 : Int) = (86744298221 : Int) * 274877906944 * (636500112109 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082F01LogDown - (1 : Rat)) / (q11EdgeS005G017082F01LogDown + (1 : Rat))) = N3.frac (86744298221) (636500112109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082F01LogDown = ((q11EdgeS005G017082F01LogDown - (1 : Rat)) / (q11EdgeS005G017082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082F01LogDown = N3.frac (86744298221) (636500112109) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (86744298221 : Int) * 636500112109 = (86744298221 : Int) * 636500112109 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082F01LogDown = q11EdgeS005G017082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082F01LogH0 : Rat := ((5436265614092580823179479386764879487908083029233908472410153393892855665070258120329850103530987424705065678103713312724 : Rat) / 5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495)
def q11EdgeS005G017082F01LogH1 : Rat := ((4495201870514387957139314154463661984373055482116525473982585699368668910682478340494216982007269 : Rat) / 13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895)
def q11EdgeS005G017082F01LogH2 : Rat := ((6671648751276713572987463763691782342751903530238262533523826488028125344 : Rat) / 32915170254658905790144155247213834573654466061534537845904154044334226295)
def q11EdgeS005G017082F01LogH3 : Rat := ((16487390841682446902642998110319282807443584206559 : Rat) / 113743653149368432216639827517345298649091418061573)
def q11EdgeS005G017082F01LogH4 : Rat := ((4524177479327149306590260 : Rat) / 40108106878762187274360219)
def q11EdgeS005G017082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082F01LogP1 : Rat := ((7524573273853783764841 : Rat) / 405132392714769568427881)
def q11EdgeS005G017082F01LogP2 : Rat := ((56619202953594649525416758106292071987755281 : Rat) / 164132255626794274482885753993283259233898150161)
def q11EdgeS005G017082F01LogP3 : Rat := ((426035341331521515354769779118955651666398421549661011264759875321 : Rat) / 66495293443755365232614455044876433482130234467746541102836674837038841)
def q11EdgeS005G017082F01LogP4 : Rat := ((3205734143100341084540306726312995915984271419229818707298733448248146893014397143388961 : Rat) / 26939397337139340776801057945112799815122365757898739691735812033918427252687254046737704325921)
def q11EdgeS005G017082F01LogP5 : Rat := ((24121781456253387647691371739226947040577827661609380672025888591966539231670360039671553420137935836219320201 : Rat) / 10914022501489152974582843948285548179207338921934712442703919901425687741411862243394271935549158012154460036807403401)
def q11EdgeS005G017082F01LogP6 : Rat := ((181506112063466044795918672790000755668467221426169094867806908454471625425600370633912838059302392962741018834447410641991464853041 : Rat) / 4421624050171135259848246861219823045918471345529696183873077539573045359468502570214584770616983852662881453346282812336819535143689342623281)
theorem q11EdgeS005G017082F01LogH6_exact : hsum (q11EdgeS005G017082F01LogY ^ 2) 6 0 = q11EdgeS005G017082F01LogH6 := by
  have hBridge1 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge8 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082F01LogH5_exact : hsum (q11EdgeS005G017082F01LogY ^ 2) 5 1 = q11EdgeS005G017082F01LogH5 := by
  have hBridge1 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge8 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7524573273853783764841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 405132392714769568427881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH6)) = q11EdgeS005G017082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F01LogY ^ 2) 5 0 q11EdgeS005G017082F01LogH6 q11EdgeS005G017082F01LogH5 q11EdgeS005G017082F01LogH6_exact hBridge32
theorem q11EdgeS005G017082F01LogH4_exact : hsum (q11EdgeS005G017082F01LogY ^ 2) 4 2 = q11EdgeS005G017082F01LogH4 := by
  have hBridge1 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge8 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F01LogH4 = N3.frac (4524177479327149306590260) (40108106878762187274360219) := by simp only [q11EdgeS005G017082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4456456319862465252706691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7524573273853783764841 : Int) * (1 : Int) * (4456456319862465252706691 : Int) = (7524573273853783764841 : Int) * 405132392714769568427881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH5) = N3.frac (7524573273853783764841) (4456456319862465252706691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4456456319862465252706691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40108106878762187274360219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4456456319862465252706691 + (7524573273853783764841 : Int) * 9) * (40108106878762187274360219 : Int) = (4524177479327149306590260 : Int) * 9 * 4456456319862465252706691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH5)) = N3.frac (4524177479327149306590260) (40108106878762187274360219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40108106878762187274360219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40108106878762187274360219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4524177479327149306590260 : Int) * 40108106878762187274360219 = (4524177479327149306590260 : Int) * 40108106878762187274360219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH5)) = q11EdgeS005G017082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F01LogY ^ 2) 4 1 q11EdgeS005G017082F01LogH5 q11EdgeS005G017082F01LogH4 q11EdgeS005G017082F01LogH5_exact hBridge32
theorem q11EdgeS005G017082F01LogH3_exact : hsum (q11EdgeS005G017082F01LogY ^ 2) 3 3 = q11EdgeS005G017082F01LogH3 := by
  have hBridge1 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge8 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F01LogH3 = N3.frac (16487390841682446902642998110319282807443584206559) (113743653149368432216639827517345298649091418061573) := by simp only [q11EdgeS005G017082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F01LogH4 = N3.frac (4524177479327149306590260) (40108106878762187274360219) := by simp only [q11EdgeS005G017082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40108106878762187274360219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16249093307052633173805689645335042664155916865939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7524573273853783764841 : Int) * (4524177479327149306590260 : Int) * (16249093307052633173805689645335042664155916865939 : Int) = (34042504947116246976758352140605734755381048660 : Int) * 405132392714769568427881 * 40108106878762187274360219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH4) = N3.frac (34042504947116246976758352140605734755381048660) (16249093307052633173805689645335042664155916865939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16249093307052633173805689645335042664155916865939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (113743653149368432216639827517345298649091418061573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16249093307052633173805689645335042664155916865939 + (34042504947116246976758352140605734755381048660 : Int) * 7) * (113743653149368432216639827517345298649091418061573 : Int) = (16487390841682446902642998110319282807443584206559 : Int) * 7 * 16249093307052633173805689645335042664155916865939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH4)) = N3.frac (16487390841682446902642998110319282807443584206559) (113743653149368432216639827517345298649091418061573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113743653149368432216639827517345298649091418061573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (113743653149368432216639827517345298649091418061573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16487390841682446902642998110319282807443584206559 : Int) * 113743653149368432216639827517345298649091418061573 = (16487390841682446902642998110319282807443584206559 : Int) * 113743653149368432216639827517345298649091418061573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH4)) = q11EdgeS005G017082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F01LogY ^ 2) 3 2 q11EdgeS005G017082F01LogH4 q11EdgeS005G017082F01LogH3 q11EdgeS005G017082F01LogH4_exact hBridge32
theorem q11EdgeS005G017082F01LogH2_exact : hsum (q11EdgeS005G017082F01LogY ^ 2) 2 4 = q11EdgeS005G017082F01LogH2 := by
  have hBridge1 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge8 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F01LogH2 = N3.frac (6671648751276713572987463763691782342751903530238262533523826488028125344) (32915170254658905790144155247213834573654466061534537845904154044334226295) := by simp only [q11EdgeS005G017082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F01LogH3 = N3.frac (16487390841682446902642998110319282807443584206559) (113743653149368432216639827517345298649091418061573) := by simp only [q11EdgeS005G017082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (113743653149368432216639827517345298649091418061573 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6583034050931781158028831049442766914730893212306907569180830808866845259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7524573273853783764841 : Int) * (16487390841682446902642998110319282807443584206559 : Int) * (6583034050931781158028831049442766914730893212306907569180830808866845259 : Int) = (17722940068986482991726542849803085604202063586270992868599135832256017 : Int) * 405132392714769568427881 * 113743653149368432216639827517345298649091418061573 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH3) = N3.frac (17722940068986482991726542849803085604202063586270992868599135832256017) (6583034050931781158028831049442766914730893212306907569180830808866845259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6583034050931781158028831049442766914730893212306907569180830808866845259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32915170254658905790144155247213834573654466061534537845904154044334226295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6583034050931781158028831049442766914730893212306907569180830808866845259 + (17722940068986482991726542849803085604202063586270992868599135832256017 : Int) * 5) * (32915170254658905790144155247213834573654466061534537845904154044334226295 : Int) = (6671648751276713572987463763691782342751903530238262533523826488028125344 : Int) * 5 * 6583034050931781158028831049442766914730893212306907569180830808866845259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH3)) = N3.frac (6671648751276713572987463763691782342751903530238262533523826488028125344) (32915170254658905790144155247213834573654466061534537845904154044334226295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32915170254658905790144155247213834573654466061534537845904154044334226295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32915170254658905790144155247213834573654466061534537845904154044334226295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6671648751276713572987463763691782342751903530238262533523826488028125344 : Int) * 32915170254658905790144155247213834573654466061534537845904154044334226295 = (6671648751276713572987463763691782342751903530238262533523826488028125344 : Int) * 32915170254658905790144155247213834573654466061534537845904154044334226295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH3)) = q11EdgeS005G017082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F01LogY ^ 2) 2 3 q11EdgeS005G017082F01LogH3 q11EdgeS005G017082F01LogH2 q11EdgeS005G017082F01LogH3_exact hBridge32
theorem q11EdgeS005G017082F01LogH1_exact : hsum (q11EdgeS005G017082F01LogY ^ 2) 1 5 = q11EdgeS005G017082F01LogH1 := by
  have hBridge1 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge8 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F01LogH1 = N3.frac (4495201870514387957139314154463661984373055482116525473982585699368668910682478340494216982007269) (13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895) := by simp only [q11EdgeS005G017082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F01LogH2 = N3.frac (6671648751276713572987463763691782342751903530238262533523826488028125344) (32915170254658905790144155247213834573654466061534537845904154044334226295) := by simp only [q11EdgeS005G017082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32915170254658905790144155247213834573654466061534537845904154044334226295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7524573273853783764841 : Int) * (6671648751276713572987463763691782342751903530238262533523826488028125344 : Int) * (13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 : Int) = (50201309886396728967139593520050014877865132063233424846176713772128413989081422782495768230304 : Int) * 405132392714769568427881 * 32915170254658905790144155247213834573654466061534537845904154044334226295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH2) = N3.frac (50201309886396728967139593520050014877865132063233424846176713772128413989081422782495768230304) (13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 + (50201309886396728967139593520050014877865132063233424846176713772128413989081422782495768230304 : Int) * 3) * (13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 : Int) = (4495201870514387957139314154463661984373055482116525473982585699368668910682478340494216982007269 : Int) * 3 * 13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH2)) = N3.frac (4495201870514387957139314154463661984373055482116525473982585699368668910682478340494216982007269) (13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4495201870514387957139314154463661984373055482116525473982585699368668910682478340494216982007269 : Int) * 13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 = (4495201870514387957139314154463661984373055482116525473982585699368668910682478340494216982007269 : Int) * 13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH2)) = q11EdgeS005G017082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F01LogY ^ 2) 1 4 q11EdgeS005G017082F01LogH2 q11EdgeS005G017082F01LogH1 q11EdgeS005G017082F01LogH2_exact hBridge32
theorem q11EdgeS005G017082F01LogH0_exact : hsum (q11EdgeS005G017082F01LogY ^ 2) 0 6 = q11EdgeS005G017082F01LogH0 := by
  have hBridge1 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge8 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082F01LogH0 = N3.frac (5436265614092580823179479386764879487908083029233908472410153393892855665070258120329850103530987424705065678103713312724) (5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495) := by simp only [q11EdgeS005G017082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082F01LogH1 = N3.frac (4495201870514387957139314154463661984373055482116525473982585699368668910682478340494216982007269) (13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895) := by simp only [q11EdgeS005G017082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7524573273853783764841 : Int) * (4495201870514387957139314154463661984373055482116525473982585699368668910682478340494216982007269 : Int) * (5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 : Int) = (33824475855450100760971632363533139200450262876225813271713042687140233071386309849685495434154208688607959884048629229 : Int) * 405132392714769568427881 * 13335001681883973684516523682830835908485571050159876147409226956789621490080190753135163641330895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH1) = N3.frac (33824475855450100760971632363533139200450262876225813271713042687140233071386309849685495434154208688607959884048629229) (5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 + (33824475855450100760971632363533139200450262876225813271713042687140233071386309849685495434154208688607959884048629229 : Int) * 1) * (5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 : Int) = (5436265614092580823179479386764879487908083029233908472410153393892855665070258120329850103530987424705065678103713312724 : Int) * 1 * 5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH1)) = N3.frac (5436265614092580823179479386764879487908083029233908472410153393892855665070258120329850103530987424705065678103713312724) (5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5436265614092580823179479386764879487908083029233908472410153393892855665070258120329850103530987424705065678103713312724 : Int) * 5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 = (5436265614092580823179479386764879487908083029233908472410153393892855665070258120329850103530987424705065678103713312724 : Int) * 5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082F01LogY ^ 2) * q11EdgeS005G017082F01LogH1)) = q11EdgeS005G017082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082F01LogY ^ 2) 0 5 q11EdgeS005G017082F01LogH1 q11EdgeS005G017082F01LogH0 q11EdgeS005G017082F01LogH1_exact hBridge32
theorem q11EdgeS005G017082F01LogP0_exact : (q11EdgeS005G017082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082F01LogP0 := by
  have hBridge1 : q11EdgeS005G017082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082F01LogP1_exact : (q11EdgeS005G017082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082F01LogP1 := by
  have hBridge1 : q11EdgeS005G017082F01LogP1 = N3.frac (7524573273853783764841) (405132392714769568427881) := by simp only [q11EdgeS005G017082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge10 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7524573273853783764841 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 1 * 405132392714769568427881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F01LogP0 * (q11EdgeS005G017082F01LogY ^ 2)) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7524573273853783764841 : Int) * 405132392714769568427881 = (7524573273853783764841 : Int) * 405132392714769568427881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F01LogP0 * (q11EdgeS005G017082F01LogY ^ 2)) = q11EdgeS005G017082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F01LogY ^ 2) 0 q11EdgeS005G017082F01LogP0 q11EdgeS005G017082F01LogP1 q11EdgeS005G017082F01LogP0_exact hBridge19
theorem q11EdgeS005G017082F01LogP2_exact : (q11EdgeS005G017082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082F01LogP2 := by
  have hBridge1 : q11EdgeS005G017082F01LogP2 = N3.frac (56619202953594649525416758106292071987755281) (164132255626794274482885753993283259233898150161) := by simp only [q11EdgeS005G017082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F01LogP1 = N3.frac (7524573273853783764841) (405132392714769568427881) := by simp only [q11EdgeS005G017082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge10 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge9.trans hBridge8
  have hInt11 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (164132255626794274482885753993283259233898150161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7524573273853783764841 : Int) * (7524573273853783764841 : Int) * (164132255626794274482885753993283259233898150161 : Int) = (56619202953594649525416758106292071987755281 : Int) * 405132392714769568427881 * 405132392714769568427881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F01LogP1 * (q11EdgeS005G017082F01LogY ^ 2)) = N3.frac (56619202953594649525416758106292071987755281) (164132255626794274482885753993283259233898150161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164132255626794274482885753993283259233898150161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (164132255626794274482885753993283259233898150161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (56619202953594649525416758106292071987755281 : Int) * 164132255626794274482885753993283259233898150161 = (56619202953594649525416758106292071987755281 : Int) * 164132255626794274482885753993283259233898150161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F01LogP1 * (q11EdgeS005G017082F01LogY ^ 2)) = q11EdgeS005G017082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F01LogY ^ 2) 1 q11EdgeS005G017082F01LogP1 q11EdgeS005G017082F01LogP2 q11EdgeS005G017082F01LogP1_exact hBridge19
theorem q11EdgeS005G017082F01LogP3_exact : (q11EdgeS005G017082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082F01LogP3 := by
  have hBridge1 : q11EdgeS005G017082F01LogP3 = N3.frac (426035341331521515354769779118955651666398421549661011264759875321) (66495293443755365232614455044876433482130234467746541102836674837038841) := by simp only [q11EdgeS005G017082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F01LogP2 = N3.frac (56619202953594649525416758106292071987755281) (164132255626794274482885753993283259233898150161) := by simp only [q11EdgeS005G017082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge10 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge9.trans hBridge8
  have hInt11 : (164132255626794274482885753993283259233898150161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (66495293443755365232614455044876433482130234467746541102836674837038841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (56619202953594649525416758106292071987755281 : Int) * (7524573273853783764841 : Int) * (66495293443755365232614455044876433482130234467746541102836674837038841 : Int) = (426035341331521515354769779118955651666398421549661011264759875321 : Int) * 164132255626794274482885753993283259233898150161 * 405132392714769568427881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F01LogP2 * (q11EdgeS005G017082F01LogY ^ 2)) = N3.frac (426035341331521515354769779118955651666398421549661011264759875321) (66495293443755365232614455044876433482130234467746541102836674837038841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66495293443755365232614455044876433482130234467746541102836674837038841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (66495293443755365232614455044876433482130234467746541102836674837038841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (426035341331521515354769779118955651666398421549661011264759875321 : Int) * 66495293443755365232614455044876433482130234467746541102836674837038841 = (426035341331521515354769779118955651666398421549661011264759875321 : Int) * 66495293443755365232614455044876433482130234467746541102836674837038841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F01LogP2 * (q11EdgeS005G017082F01LogY ^ 2)) = q11EdgeS005G017082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F01LogY ^ 2) 2 q11EdgeS005G017082F01LogP2 q11EdgeS005G017082F01LogP3 q11EdgeS005G017082F01LogP2_exact hBridge19
theorem q11EdgeS005G017082F01LogP4_exact : (q11EdgeS005G017082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082F01LogP4 := by
  have hBridge1 : q11EdgeS005G017082F01LogP4 = N3.frac (3205734143100341084540306726312995915984271419229818707298733448248146893014397143388961) (26939397337139340776801057945112799815122365757898739691735812033918427252687254046737704325921) := by simp only [q11EdgeS005G017082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F01LogP3 = N3.frac (426035341331521515354769779118955651666398421549661011264759875321) (66495293443755365232614455044876433482130234467746541102836674837038841) := by simp only [q11EdgeS005G017082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge10 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge9.trans hBridge8
  have hInt11 : (66495293443755365232614455044876433482130234467746541102836674837038841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26939397337139340776801057945112799815122365757898739691735812033918427252687254046737704325921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (426035341331521515354769779118955651666398421549661011264759875321 : Int) * (7524573273853783764841 : Int) * (26939397337139340776801057945112799815122365757898739691735812033918427252687254046737704325921 : Int) = (3205734143100341084540306726312995915984271419229818707298733448248146893014397143388961 : Int) * 66495293443755365232614455044876433482130234467746541102836674837038841 * 405132392714769568427881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F01LogP3 * (q11EdgeS005G017082F01LogY ^ 2)) = N3.frac (3205734143100341084540306726312995915984271419229818707298733448248146893014397143388961) (26939397337139340776801057945112799815122365757898739691735812033918427252687254046737704325921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26939397337139340776801057945112799815122365757898739691735812033918427252687254046737704325921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26939397337139340776801057945112799815122365757898739691735812033918427252687254046737704325921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3205734143100341084540306726312995915984271419229818707298733448248146893014397143388961 : Int) * 26939397337139340776801057945112799815122365757898739691735812033918427252687254046737704325921 = (3205734143100341084540306726312995915984271419229818707298733448248146893014397143388961 : Int) * 26939397337139340776801057945112799815122365757898739691735812033918427252687254046737704325921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F01LogP3 * (q11EdgeS005G017082F01LogY ^ 2)) = q11EdgeS005G017082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F01LogY ^ 2) 3 q11EdgeS005G017082F01LogP3 q11EdgeS005G017082F01LogP4 q11EdgeS005G017082F01LogP3_exact hBridge19
theorem q11EdgeS005G017082F01LogP5_exact : (q11EdgeS005G017082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082F01LogP5 := by
  have hBridge1 : q11EdgeS005G017082F01LogP5 = N3.frac (24121781456253387647691371739226947040577827661609380672025888591966539231670360039671553420137935836219320201) (10914022501489152974582843948285548179207338921934712442703919901425687741411862243394271935549158012154460036807403401) := by simp only [q11EdgeS005G017082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F01LogP4 = N3.frac (3205734143100341084540306726312995915984271419229818707298733448248146893014397143388961) (26939397337139340776801057945112799815122365757898739691735812033918427252687254046737704325921) := by simp only [q11EdgeS005G017082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge10 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge9.trans hBridge8
  have hInt11 : (26939397337139340776801057945112799815122365757898739691735812033918427252687254046737704325921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10914022501489152974582843948285548179207338921934712442703919901425687741411862243394271935549158012154460036807403401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3205734143100341084540306726312995915984271419229818707298733448248146893014397143388961 : Int) * (7524573273853783764841 : Int) * (10914022501489152974582843948285548179207338921934712442703919901425687741411862243394271935549158012154460036807403401 : Int) = (24121781456253387647691371739226947040577827661609380672025888591966539231670360039671553420137935836219320201 : Int) * 26939397337139340776801057945112799815122365757898739691735812033918427252687254046737704325921 * 405132392714769568427881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F01LogP4 * (q11EdgeS005G017082F01LogY ^ 2)) = N3.frac (24121781456253387647691371739226947040577827661609380672025888591966539231670360039671553420137935836219320201) (10914022501489152974582843948285548179207338921934712442703919901425687741411862243394271935549158012154460036807403401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10914022501489152974582843948285548179207338921934712442703919901425687741411862243394271935549158012154460036807403401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10914022501489152974582843948285548179207338921934712442703919901425687741411862243394271935549158012154460036807403401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24121781456253387647691371739226947040577827661609380672025888591966539231670360039671553420137935836219320201 : Int) * 10914022501489152974582843948285548179207338921934712442703919901425687741411862243394271935549158012154460036807403401 = (24121781456253387647691371739226947040577827661609380672025888591966539231670360039671553420137935836219320201 : Int) * 10914022501489152974582843948285548179207338921934712442703919901425687741411862243394271935549158012154460036807403401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F01LogP4 * (q11EdgeS005G017082F01LogY ^ 2)) = q11EdgeS005G017082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F01LogY ^ 2) 4 q11EdgeS005G017082F01LogP4 q11EdgeS005G017082F01LogP5 q11EdgeS005G017082F01LogP4_exact hBridge19
theorem q11EdgeS005G017082F01LogP6_exact : (q11EdgeS005G017082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082F01LogP6 := by
  have hBridge1 : q11EdgeS005G017082F01LogP6 = N3.frac (181506112063466044795918672790000755668467221426169094867806908454471625425600370633912838059302392962741018834447410641991464853041) (4421624050171135259848246861219823045918471345529696183873077539573045359468502570214584770616983852662881453346282812336819535143689342623281) := by simp only [q11EdgeS005G017082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082F01LogP5 = N3.frac (24121781456253387647691371739226947040577827661609380672025888591966539231670360039671553420137935836219320201) (10914022501489152974582843948285548179207338921934712442703919901425687741411862243394271935549158012154460036807403401) := by simp only [q11EdgeS005G017082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge10 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge9.trans hBridge8
  have hInt11 : (10914022501489152974582843948285548179207338921934712442703919901425687741411862243394271935549158012154460036807403401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4421624050171135259848246861219823045918471345529696183873077539573045359468502570214584770616983852662881453346282812336819535143689342623281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24121781456253387647691371739226947040577827661609380672025888591966539231670360039671553420137935836219320201 : Int) * (7524573273853783764841 : Int) * (4421624050171135259848246861219823045918471345529696183873077539573045359468502570214584770616983852662881453346282812336819535143689342623281 : Int) = (181506112063466044795918672790000755668467221426169094867806908454471625425600370633912838059302392962741018834447410641991464853041 : Int) * 10914022501489152974582843948285548179207338921934712442703919901425687741411862243394271935549158012154460036807403401 * 405132392714769568427881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082F01LogP5 * (q11EdgeS005G017082F01LogY ^ 2)) = N3.frac (181506112063466044795918672790000755668467221426169094867806908454471625425600370633912838059302392962741018834447410641991464853041) (4421624050171135259848246861219823045918471345529696183873077539573045359468502570214584770616983852662881453346282812336819535143689342623281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4421624050171135259848246861219823045918471345529696183873077539573045359468502570214584770616983852662881453346282812336819535143689342623281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4421624050171135259848246861219823045918471345529696183873077539573045359468502570214584770616983852662881453346282812336819535143689342623281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (181506112063466044795918672790000755668467221426169094867806908454471625425600370633912838059302392962741018834447410641991464853041 : Int) * 4421624050171135259848246861219823045918471345529696183873077539573045359468502570214584770616983852662881453346282812336819535143689342623281 = (181506112063466044795918672790000755668467221426169094867806908454471625425600370633912838059302392962741018834447410641991464853041 : Int) * 4421624050171135259848246861219823045918471345529696183873077539573045359468502570214584770616983852662881453346282812336819535143689342623281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082F01LogP5 * (q11EdgeS005G017082F01LogY ^ 2)) = q11EdgeS005G017082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F01LogY ^ 2) 5 q11EdgeS005G017082F01LogP5 q11EdgeS005G017082F01LogP6 q11EdgeS005G017082F01LogP5_exact hBridge19
def q11EdgeS005G017082F01LogPositive : QI := ⟨((1825813133667 : Rat) / 1099511627776), ((912906566847 : Rat) / 549755813888)⟩
theorem q11EdgeS005G017082F01LogPositive_exact : logPos q11EdgeS005G017082F01LogArgument q11EdgeS005G017082F01LogK = q11EdgeS005G017082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082F01LogArgument q11EdgeS005G017082F01LogK q11EdgeS005G017082F01LogDown q11EdgeS005G017082F01LogUp q11EdgeS005G017082F01LogY q11EdgeS005G017082F01LogH0 q11EdgeS005G017082F01LogP6 q11EdgeS005G017082F01LogPositive
    q11EdgeS005G017082F01LogDown_exact q11EdgeS005G017082F01LogUp_exact q11EdgeS005G017082F01LogY_exact q11EdgeS005G017082F01LogH0_exact q11EdgeS005G017082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F01LogDown = N3.frac (361622205165) (274877906944) := by simp only [q11EdgeS005G017082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082F01LogUp = N3.frac (1446488820661) (1099511627776) := by simp only [q11EdgeS005G017082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082F01LogY = N3.frac (86744298221) (636500112109) := by simp only [q11EdgeS005G017082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082F01LogH0 = N3.frac (5436265614092580823179479386764879487908083029233908472410153393892855665070258120329850103530987424705065678103713312724) (5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495) := by simp only [q11EdgeS005G017082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082F01LogP6 = N3.frac (181506112063466044795918672790000755668467221426169094867806908454471625425600370633912838059302392962741018834447410641991464853041) (4421624050171135259848246861219823045918471345529696183873077539573045359468502570214584770616983852662881453346282812336819535143689342623281) := by simp only [q11EdgeS005G017082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (361622205165 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (636500112109 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 636500112109 ≤ (86744298221 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G017082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (86744298221 : Int) * (5436265614092580823179479386764879487908083029233908472410153393892855665070258120329850103530987424705065678103713312724 : Int) * (3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955 : Int) = (471565045637414531229426429333054906708224517724295217696164896628197151932163763307339420268919698283217000150820097366418489864004 : Int) * 636500112109 * 5402441138237130722418507754401346348707632766357682659138440351205715431998871810480164608096833216016457718219664683495 := by decide +kernel
  have hBridge21 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogH0) = N3.frac (471565045637414531229426429333054906708224517724295217696164896628197151932163763307339420268919698283217000150820097366418489864004) (3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (471565045637414531229426429333054906708224517724295217696164896628197151932163763307339420268919698283217000150820097366418489864004 : Int) * (3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955 : Int) = (943130091274829062458852858666109813416449035448590435392329793256394303864327526614678840537839396566434000301640194732836979728008 : Int) * 1 * 3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogH0)) = N3.frac (943130091274829062458852858666109813416449035448590435392329793256394303864327526614678840537839396566434000301640194732836979728008) (3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4421624050171135259848246861219823045918471345529696183873077539573045359468502570214584770616983852662881453346282812336819535143689342623281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2814364203637778233529211973493524733220248866303555697023923331765093255296244090595937850684594271319366783237885863250805442387459532003586868653409629 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (86744298221 : Int) * (181506112063466044795918672790000755668467221426169094867806908454471625425600370633912838059302392962741018834447410641991464853041 : Int) * (2814364203637778233529211973493524733220248866303555697023923331765093255296244090595937850684594271319366783237885863250805442387459532003586868653409629 : Int) = (15744620313767544268684514436158343656520876861354852898786683039218732876900884598236266040736605658378938679364684016470156692548828442740061 : Int) * 636500112109 * 4421624050171135259848246861219823045918471345529696183873077539573045359468502570214584770616983852662881453346282812336819535143689342623281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogP6) = N3.frac (15744620313767544268684514436158343656520876861354852898786683039218732876900884598236266040736605658378938679364684016470156692548828442740061) (2814364203637778233529211973493524733220248866303555697023923331765093255296244090595937850684594271319366783237885863250805442387459532003586868653409629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (636500112109 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (86744298221 : Int) * (86744298221 : Int) * (405132392714769568427881 : Int) = (7524573273853783764841 : Int) * 636500112109 * 636500112109 := by decide +kernel
  have hBridge36 : (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) = N3.frac (7524573273853783764841) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G017082F01LogY ^ 2) = (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogY) := pow_two q11EdgeS005G017082F01LogY
  have hBridge38 : (q11EdgeS005G017082F01LogY ^ 2) = N3.frac (7524573273853783764841) (405132392714769568427881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 405132392714769568427881 - (7524573273853783764841 : Int) * 1) * (405132392714769568427881 : Int) = (397607819440915784663040 : Int) * 1 * 405132392714769568427881 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G017082F01LogY ^ 2)) = N3.frac (397607819440915784663040) (405132392714769568427881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2814364203637778233529211973493524733220248866303555697023923331765093255296244090595937850684594271319366783237885863250805442387459532003586868653409629 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (405132392714769568427881 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2762092674502133321647714369758212490432356994696857575324329222979600620825046280973967836793792074511226772919910939297668882257106776854992952607375360 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (397607819440915784663040 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (15744620313767544268684514436158343656520876861354852898786683039218732876900884598236266040736605658378938679364684016470156692548828442740061 : Int) * 405132392714769568427881 * (2762092674502133321647714369758212490432356994696857575324329222979600620825046280973967836793792074511226772919910939297668882257106776854992952607375360 : Int) = (15744620313767544268684514436158343656520876861354852898786683039218732876900884598236266040736605658378938679364684016470156692548828442740061 : Int) * 2814364203637778233529211973493524733220248866303555697023923331765093255296244090595937850684594271319366783237885863250805442387459532003586868653409629 * (397607819440915784663040 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogP6) / ((1 : Rat) - (q11EdgeS005G017082F01LogY ^ 2))) = N3.frac (15744620313767544268684514436158343656520876861354852898786683039218732876900884598236266040736605658378938679364684016470156692548828442740061) (2762092674502133321647714369758212490432356994696857575324329222979600620825046280973967836793792074511226772919910939297668882257106776854992952607375360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2762092674502133321647714369758212490432356994696857575324329222979600620825046280973967836793792074511226772919910939297668882257106776854992952607375360 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1381046337251066660823857184879106245216178497348428787662164611489800310412523140486983918396896037255613386459955469648834441128553388427496476303687680 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (15744620313767544268684514436158343656520876861354852898786683039218732876900884598236266040736605658378938679364684016470156692548828442740061 : Int) * (1381046337251066660823857184879106245216178497348428787662164611489800310412523140486983918396896037255613386459955469648834441128553388427496476303687680 : Int) = (15744620313767544268684514436158343656520876861354852898786683039218732876900884598236266040736605658378938679364684016470156692548828442740061 : Int) * 1 * 2762092674502133321647714369758212490432356994696857575324329222979600620825046280973967836793792074511226772919910939297668882257106776854992952607375360 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogP6) / ((1 : Rat) - (q11EdgeS005G017082F01LogY ^ 2)))) = N3.frac (15744620313767544268684514436158343656520876861354852898786683039218732876900884598236266040736605658378938679364684016470156692548828442740061) (1381046337251066660823857184879106245216178497348428787662164611489800310412523140486983918396896037255613386459955469648834441128553388427496476303687680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G017082F01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G017082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G017082F01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G017082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1446488820661 : Int) * 274877906944 - (361622205165 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G017082F01LogUp - q11EdgeS005G017082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1446488820660 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (361622205165 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1446488820660 : Int) = (1 : Int) * 1099511627776 * (361622205165 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G017082F01LogUp - q11EdgeS005G017082F01LogDown) / q11EdgeS005G017082F01LogDown) = N3.frac (1) (1446488820660) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1381046337251066660823857184879106245216178497348428787662164611489800310412523140486983918396896037255613386459955469648834441128553388427496476303687680 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((943130091274829062458852858666109813416449035448590435392329793256394303864327526614678840537839396566434000301640194732836979728008 : Int) * 1381046337251066660823857184879106245216178497348428787662164611489800310412523140486983918396896037255613386459955469648834441128553388427496476303687680 - (15744620313767544268684514436158343656520876861354852898786683039218732876900884598236266040736605658378938679364684016470156692548828442740061 : Int) * 3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955) * (45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440 : Int) = (12499863300843649441507172826968074677578042717066561906545492201178029047247444927766297056124697206375858983299017982818329484081200704851854831960592131 : Int) * 3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955 * 1381046337251066660823857184879106245216178497348428787662164611489800310412523140486983918396896037255613386459955469648834441128553388427496476303687680 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogP6) / ((1 : Rat) - (q11EdgeS005G017082F01LogY ^ 2))))) = N3.frac (12499863300843649441507172826968074677578042717066561906545492201178029047247444927766297056124697206375858983299017982818329484081200704851854831960592131) (45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G017082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4346325791290779095381478033162165269101513901948752402577536790767994903909040797812506609639889643615268874471524286118653922771669561205614444544000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((12499863300843649441507172826968074677578042717066561906545492201178029047247444927766297056124697206375858983299017982818329484081200704851854831960592131 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440) * (4346325791290779095381478033162165269101513901948752402577536790767994903909040797812506609639889643615268874471524286118653922771669561205614444544000000000000000000000 : Int) = (7217366794916717567000137138647842217096059503080956488199802939648563122337458704545379040591860984345415172933227186312649839274292330363494606642534637752629129863571 : Int) * 45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogP6) / ((1 : Rat) - (q11EdgeS005G017082F01LogY ^ 2))))) + ((q11EdgeS005G017082F01LogK : Rat) * L2.lo)) = N3.frac (7217366794916717567000137138647842217096059503080956488199802939648563122337458704545379040591860984345415172933227186312649839274292330363494606642534637752629129863571) (4346325791290779095381478033162165269101513901948752402577536790767994903909040797812506609639889643615268874471524286118653922771669561205614444544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1381046337251066660823857184879106245216178497348428787662164611489800310412523140486983918396896037255613386459955469648834441128553388427496476303687680 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((943130091274829062458852858666109813416449035448590435392329793256394303864327526614678840537839396566434000301640194732836979728008 : Int) * 1381046337251066660823857184879106245216178497348428787662164611489800310412523140486983918396896037255613386459955469648834441128553388427496476303687680 + (15744620313767544268684514436158343656520876861354852898786683039218732876900884598236266040736605658378938679364684016470156692548828442740061 : Int) * 3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955) * (45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440 : Int) = (12499863301882794382215830748701252630364493398396939779394912492497950127835881297641755439608290765064474956752027935656398629168231046560077509181436157 : Int) * 3438654390150207271445868345292942789132946063050666816135062516893847205788833273332144574174408391122350352035874902932955501940955 * 1381046337251066660823857184879106245216178497348428787662164611489800310412523140486983918396896037255613386459955469648834441128553388427496476303687680 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogP6) / ((1 : Rat) - (q11EdgeS005G017082F01LogY ^ 2))))) = N3.frac (12499863301882794382215830748701252630364493398396939779394912492497950127835881297641755439608290765064474956752027935656398629168231046560077509181436157) (45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1446488820660 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((12499863301882794382215830748701252630364493398396939779394912492497950127835881297641755439608290765064474956752027935656398629168231046560077509181436157 : Int) * 1446488820660 + (1 : Int) * 45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440) * (45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440 : Int) = (12499863301914301386264773606852679615276183691343979838140372904159374210244360276313721350629001570166603874597400674849248057918832045731191463843852541 : Int) * 45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440 * 1446488820660 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogP6) / ((1 : Rat) - (q11EdgeS005G017082F01LogY ^ 2))))) + ((q11EdgeS005G017082F01LogUp - q11EdgeS005G017082F01LogDown) / q11EdgeS005G017082F01LogDown)) = N3.frac (12499863301914301386264773606852679615276183691343979838140372904159374210244360276313721350629001570166603874597400674849248057918832045731191463843852541) (45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G017082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4346325791290779095381478033162165269101513901948752402577536790767994903909040797812506609639889643615268874471524286118653922771669561205614444544000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((12499863301914301386264773606852679615276183691343979838140372904159374210244360276313721350629001570166603874597400674849248057918832045731191463843852541 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440) * (4346325791290779095381478033162165269101513901948752402577536790767994903909040797812506609639889643615268874471524286118653922771669561205614444544000000000000000000000 : Int) = (7217366795018822893161402496441953024258584255552826809834014335275236006609330100887251362196735680224672931065453923381759666062621302405212107805802243880960768908909 : Int) * 45574529129285199807187287101010506092133890412498149992851432179163410243613263636070469307097569229435241753178530498411536557242261818107383718021693440 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogP6) / ((1 : Rat) - (q11EdgeS005G017082F01LogY ^ 2))))) + ((q11EdgeS005G017082F01LogUp - q11EdgeS005G017082F01LogDown) / q11EdgeS005G017082F01LogDown)) + ((q11EdgeS005G017082F01LogK : Rat) * L2.hi)) = N3.frac (7217366795018822893161402496441953024258584255552826809834014335275236006609330100887251362196735680224672931065453923381759666062621302405212107805802243880960768908909) (4346325791290779095381478033162165269101513901948752402577536790767994903909040797812506609639889643615268874471524286118653922771669561205614444544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4346325791290779095381478033162165269101513901948752402577536790767994903909040797812506609639889643615268874471524286118653922771669561205614444544000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1825813133667 : Int) * 4346325791290779095381478033162165269101513901948752402577536790767994903909040797812506609639889643615268874471524286118653922771669561205614444544000000000000000000000 ≤ (7217366794916717567000137138647842217096059503080956488199802939648563122337458704545379040591860984345415172933227186312649839274292330363494606642534637752629129863571 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (7217366794916717567000137138647842217096059503080956488199802939648563122337458704545379040591860984345415172933227186312649839274292330363494606642534637752629129863571 : Int) * 1099511627776 < ((1825813133667 : Int)+1) * 4346325791290779095381478033162165269101513901948752402577536790767994903909040797812506609639889643615268874471524286118653922771669561205614444544000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogP6) / ((1 : Rat) - (q11EdgeS005G017082F01LogY ^ 2))))) + ((q11EdgeS005G017082F01LogK : Rat) * L2.lo))) = N3.frac (1825813133667) 1099511627776 := root129_rdn_cert (1825813133667 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4346325791290779095381478033162165269101513901948752402577536790767994903909040797812506609639889643615268874471524286118653922771669561205614444544000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1825813133694 : Int)-1) * 4346325791290779095381478033162165269101513901948752402577536790767994903909040797812506609639889643615268874471524286118653922771669561205614444544000000000000000000000 < (7217366795018822893161402496441953024258584255552826809834014335275236006609330100887251362196735680224672931065453923381759666062621302405212107805802243880960768908909 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (7217366795018822893161402496441953024258584255552826809834014335275236006609330100887251362196735680224672931065453923381759666062621302405212107805802243880960768908909 : Int) * 1099511627776 ≤ (1825813133694 : Int) * 4346325791290779095381478033162165269101513901948752402577536790767994903909040797812506609639889643615268874471524286118653922771669561205614444544000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogP6) / ((1 : Rat) - (q11EdgeS005G017082F01LogY ^ 2))))) + ((q11EdgeS005G017082F01LogUp - q11EdgeS005G017082F01LogDown) / q11EdgeS005G017082F01LogDown)) + ((q11EdgeS005G017082F01LogK : Rat) * L2.hi))) = N3.frac (1825813133694) 1099511627776 := root129_rup_cert (1825813133694 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G017082F01LogPositive.lo = N3.frac (1825813133667) (1099511627776) := by simp only [q11EdgeS005G017082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G017082F01LogPositive.hi = N3.frac (912906566847) (549755813888) := by simp only [q11EdgeS005G017082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1825813133667 : Int) * 1099511627776 = (1825813133667 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogP6) / ((1 : Rat) - (q11EdgeS005G017082F01LogY ^ 2))))) + ((q11EdgeS005G017082F01LogK : Rat) * L2.lo))) = q11EdgeS005G017082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1825813133694 : Int) * 549755813888 = (912906566847 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082F01LogY * q11EdgeS005G017082F01LogP6) / ((1 : Rat) - (q11EdgeS005G017082F01LogY ^ 2))))) + ((q11EdgeS005G017082F01LogUp - q11EdgeS005G017082F01LogDown) / q11EdgeS005G017082F01LogDown)) + ((q11EdgeS005G017082F01LogK : Rat) * L2.hi))) = q11EdgeS005G017082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G017082F01LogValue : QI := ⟨((1825813133667 : Rat) / 1099511627776), ((912906566847 : Rat) / 549755813888)⟩
theorem q11EdgeS005G017082F01LogValue_exact : logI q11EdgeS005G017082F01LogArgument = q11EdgeS005G017082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082F01LogArgument q11EdgeS005G017082F01LogK q11EdgeS005G017082F01LogPositive q11EdgeS005G017082F01LogValue q11EdgeS005G017082F01LogK_exact q11EdgeS005G017082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F01LogArgument = N3.frac (108571613743850892931843553724990113199318761) (20631986582389615662979396202888244025000000) := by simp only [q11EdgeS005G017082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20631986582389615662979396202888244025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20631986582389615662979396202888244025000000 < (108571613743850892931843553724990113199318761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082F01LogPositive.lo = N3.frac (1825813133667) (1099511627776) := by simp only [q11EdgeS005G017082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082F01LogPositive.hi = N3.frac (912906566847) (549755813888) := by simp only [q11EdgeS005G017082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082F01LogValue.lo = N3.frac (1825813133667) (1099511627776) := by simp only [q11EdgeS005G017082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082F01LogValue.hi = N3.frac (912906566847) (549755813888) := by simp only [q11EdgeS005G017082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1825813133667 : Int) * 1099511627776 = (1825813133667 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082F01LogPositive.lo = q11EdgeS005G017082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (912906566847 : Int) * 549755813888 = (912906566847 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082F01LogPositive.hi = q11EdgeS005G017082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082F01AtanMagnitude : Rat := ((9326871846687606603181 : Rat) / 4645543595675000000000)
def q11EdgeS005G017082F01AtanReduced : Rat := ((4645543595675000000000 : Rat) / 9326871846687606603181)
def q11EdgeS005G017082F01AtanRatio : Rat := ((-35784655337606603181 : Rat) / 23299287289050213206362)
def q11EdgeS005G017082F01AtanDown : Rat := ((-422176483 : Rat) / 274877906944)
def q11EdgeS005G017082F01AtanUp : Rat := ((-1688705931 : Rat) / 1099511627776)
def q11EdgeS005G017082F01AtanIndex : Nat := 2
theorem q11EdgeS005G017082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082F01AtanArgument = q11EdgeS005G017082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082F01AtanArgument = N3.frac (9326871846687606603181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4645543595675000000000 ≤ (9326871846687606603181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G017082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082F01AtanMagnitude = N3.frac (9326871846687606603181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9326871846687606603181 : Int) * 4645543595675000000000 = (9326871846687606603181 : Int) * 4645543595675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082F01AtanArgument = q11EdgeS005G017082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082F01AtanMagnitude = q11EdgeS005G017082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G017082F01AtanMagnitude = N3.frac (9326871846687606603181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4645543595675000000000 < (9326871846687606603181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G017082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4645543595675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9326871846687606603181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9326871846687606603181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4645543595675000000000 * (9326871846687606603181 : Int) = (4645543595675000000000 : Int) * 1 * (9326871846687606603181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G017082F01AtanMagnitude) = N3.frac (4645543595675000000000) (9326871846687606603181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G017082F01AtanReduced = N3.frac (4645543595675000000000) (9326871846687606603181) := by simp only [q11EdgeS005G017082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (9326871846687606603181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9326871846687606603181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4645543595675000000000 : Int) * 9326871846687606603181 = (4645543595675000000000 : Int) * 9326871846687606603181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G017082F01AtanMagnitude) = q11EdgeS005G017082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G017082F01AtanIndex_exact : atIdx q11EdgeS005G017082F01AtanReduced = q11EdgeS005G017082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G017082F01AtanReduced = N3.frac (4645543595675000000000) (9326871846687606603181) := by simp only [q11EdgeS005G017082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9326871846687606603181 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9326871846687606603181 ≤ (4645543595675000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (9326871846687606603181 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 9326871846687606603181 ≤ (4645543595675000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (9326871846687606603181 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (4645543595675000000000 : Int) * 8 < (5 : Int) * 9326871846687606603181 := by decide +kernel
  have hBridge37 : q11EdgeS005G017082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G017082F01AtanIndex]
theorem q11EdgeS005G017082F01AtanRatio_exact : (q11EdgeS005G017082F01AtanReduced - (q11EdgeS005G017082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082F01AtanReduced * ((q11EdgeS005G017082F01AtanIndex : Rat) / 4)) = q11EdgeS005G017082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G017082F01AtanReduced = N3.frac (4645543595675000000000) (9326871846687606603181) := by simp only [q11EdgeS005G017082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G017082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G017082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G017082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9326871846687606603181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18653743693375213206362 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4645543595675000000000 : Int) * 2 - (1 : Int) * 9326871846687606603181) * (18653743693375213206362 : Int) = (-35784655337606603181 : Int) * 9326871846687606603181 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082F01AtanReduced - ((q11EdgeS005G017082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-35784655337606603181) (18653743693375213206362) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9326871846687606603181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9326871846687606603181 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4645543595675000000000 : Int) * (1 : Int) * (9326871846687606603181 : Int) = (2322771797837500000000 : Int) * 9326871846687606603181 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082F01AtanReduced * ((q11EdgeS005G017082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2322771797837500000000) (9326871846687606603181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9326871846687606603181 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9326871846687606603181 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9326871846687606603181 + (2322771797837500000000 : Int) * 1) * (9326871846687606603181 : Int) = (11649643644525106603181 : Int) * 1 * 9326871846687606603181 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082F01AtanReduced * ((q11EdgeS005G017082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11649643644525106603181) (9326871846687606603181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18653743693375213206362 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9326871846687606603181 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23299287289050213206362 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11649643644525106603181 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-35784655337606603181 : Int) * 9326871846687606603181 * (23299287289050213206362 : Int) = (-35784655337606603181 : Int) * 18653743693375213206362 * (11649643644525106603181 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082F01AtanReduced - ((q11EdgeS005G017082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082F01AtanReduced * ((q11EdgeS005G017082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-35784655337606603181) (23299287289050213206362) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082F01AtanRatio = N3.frac (-35784655337606603181) (23299287289050213206362) := by simp only [q11EdgeS005G017082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (23299287289050213206362 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (23299287289050213206362 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-35784655337606603181 : Int) * 23299287289050213206362 = (-35784655337606603181 : Int) * 23299287289050213206362 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082F01AtanReduced - ((q11EdgeS005G017082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082F01AtanReduced * ((q11EdgeS005G017082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082F01AtanDown_exact : rdn q11EdgeS005G017082F01AtanRatio = q11EdgeS005G017082F01AtanDown := by
  have hBridge1 : q11EdgeS005G017082F01AtanRatio = N3.frac (-35784655337606603181) (23299287289050213206362) := by simp only [q11EdgeS005G017082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (23299287289050213206362 : Nat) := by decide +kernel
  have hInt3 : (-1688705932 : Int) * 23299287289050213206362 ≤ (-35784655337606603181 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-35784655337606603181 : Int) * 1099511627776 < ((-1688705932 : Int)+1) * 23299287289050213206362 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082F01AtanRatio) = N3.frac (-1688705932) 1099511627776 := root129_rdn_cert (-1688705932 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1688705932 : Int) * 274877906944 = (-422176483 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082F01AtanRatio) = q11EdgeS005G017082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082F01AtanUp_exact : rup q11EdgeS005G017082F01AtanRatio = q11EdgeS005G017082F01AtanUp := by
  have hBridge1 : q11EdgeS005G017082F01AtanRatio = N3.frac (-35784655337606603181) (23299287289050213206362) := by simp only [q11EdgeS005G017082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (23299287289050213206362 : Nat) := by decide +kernel
  have hInt3 : ((-1688705931 : Int)-1) * 23299287289050213206362 < (-35784655337606603181 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-35784655337606603181 : Int) * 1099511627776 ≤ (-1688705931 : Int) * 23299287289050213206362 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082F01AtanRatio) = N3.frac (-1688705931) 1099511627776 := root129_rup_cert (-1688705931 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082F01AtanUp = N3.frac (-1688705931) (1099511627776) := by simp only [q11EdgeS005G017082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1688705931 : Int) * 1099511627776 = (-1688705931 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082F01AtanRatio) = q11EdgeS005G017082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082F01AtanH0 : Rat := ((8532990257438050124526542888431200411147742921636069684571097399779261078289518078539557748291938439263180556440678733 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G017082F01AtanH1 : Rat := ((37644371563228907888293996477466447410996175424063031391759968440553696623109115396885292763163 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G017082F01AtanH2 : Rat := ((298931384968715730564288711137348319203772320438221108814603947622597053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G017082F01AtanH3 : Rat := ((565189049361997652188914033821591909892278449519 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G017082F01AtanH4 : Rat := ((831134896888212373366895 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G017082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082F01AtanP1 : Rat := ((178232982798249289 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G017082F01AtanP2 : Rat := ((31766996157161026952901523389005521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G017082F01AtanP3 : Rat := ((5661926479631332584117534089628677554584149555324569 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G017082F01AtanP4 : Rat := ((1009142044849083453837018156675528752749354877136527983942261368481441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G017082F01AtanP5 : Rat := ((179862396720576803745018067379486761475589648909516329587393178638361595529539287945449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G017082F01AtanP6 : Rat := ((32057411460750454791539703052276060705146463866278171697836951262200154977029788133034343698938935035761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G017082F01AtanH6_exact : hsum (-q11EdgeS005G017082F01AtanDown ^ 2) 6 0 = q11EdgeS005G017082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge8 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (-178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082F01AtanH5_exact : hsum (-q11EdgeS005G017082F01AtanDown ^ 2) 5 1 = q11EdgeS005G017082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge8 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (-178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-178232982798249289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH6)) = q11EdgeS005G017082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F01AtanDown ^ 2) 5 0 q11EdgeS005G017082F01AtanH6 q11EdgeS005G017082F01AtanH5 q11EdgeS005G017082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_28b4744ed4561e9d : q11EdgeS005G017082F01AtanH4 = N3.frac (831134896888212373366895) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanH4_exact : hsum (-q11EdgeS005G017082F01AtanDown ^ 2) 4 2 = q11EdgeS005G017082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge8 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (-178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F01AtanH4 = N3.frac (831134896888212373366895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_28b4744ed4561e9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-178232982798249289 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-178232982798249289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH5) = N3.frac (-178232982798249289) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-178232982798249289 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831134896888212373366895 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH5)) = N3.frac (831134896888212373366895) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831134896888212373366895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831134896888212373366895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH5)) = q11EdgeS005G017082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F01AtanDown ^ 2) 4 1 q11EdgeS005G017082F01AtanH5 q11EdgeS005G017082F01AtanH4 q11EdgeS005G017082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_18cbfca15987c257 : q11EdgeS005G017082F01AtanH3 = N3.frac (565189049361997652188914033821591909892278449519) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanH3_exact : hsum (-q11EdgeS005G017082F01AtanDown ^ 2) 3 3 = q11EdgeS005G017082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge8 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (-178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F01AtanH3 = N3.frac (565189049361997652188914033821591909892278449519) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_18cbfca15987c257
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F01AtanH4 = N3.frac (831134896888212373366895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_28b4744ed4561e9d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-178232982798249289 : Int) * (831134896888212373366895 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-148135651780101452458582915452016469887655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH4) = N3.frac (-148135651780101452458582915452016469887655) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-148135651780101452458582915452016469887655 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565189049361997652188914033821591909892278449519 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH4)) = N3.frac (565189049361997652188914033821591909892278449519) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565189049361997652188914033821591909892278449519 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565189049361997652188914033821591909892278449519 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH4)) = q11EdgeS005G017082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F01AtanDown ^ 2) 3 2 q11EdgeS005G017082F01AtanH4 q11EdgeS005G017082F01AtanH3 q11EdgeS005G017082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d34099e204320caa : q11EdgeS005G017082F01AtanH2 = N3.frac (298931384968715730564288711137348319203772320438221108814603947622597053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanH2_exact : hsum (-q11EdgeS005G017082F01AtanDown ^ 2) 2 4 = q11EdgeS005G017082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge8 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (-178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F01AtanH2 = N3.frac (298931384968715730564288711137348319203772320438221108814603947622597053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d34099e204320caa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F01AtanH3 = N3.frac (565189049361997652188914033821591909892278449519) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_18cbfca15987c257
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-178232982798249289 : Int) * (565189049361997652188914033821591909892278449519 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-100735330112695795830429505069141103267383781751771174576564141991 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH3) = N3.frac (-100735330112695795830429505069141103267383781751771174576564141991) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-100735330112695795830429505069141103267383781751771174576564141991 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298931384968715730564288711137348319203772320438221108814603947622597053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH3)) = N3.frac (298931384968715730564288711137348319203772320438221108814603947622597053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298931384968715730564288711137348319203772320438221108814603947622597053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298931384968715730564288711137348319203772320438221108814603947622597053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH3)) = q11EdgeS005G017082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F01AtanDown ^ 2) 2 3 q11EdgeS005G017082F01AtanH3 q11EdgeS005G017082F01AtanH2 q11EdgeS005G017082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ece6604acd52f03f : q11EdgeS005G017082F01AtanH1 = N3.frac (37644371563228907888293996477466447410996175424063031391759968440553696623109115396885292763163) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanH1_exact : hsum (-q11EdgeS005G017082F01AtanDown ^ 2) 1 5 = q11EdgeS005G017082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge8 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (-178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F01AtanH1 = N3.frac (37644371563228907888293996477466447410996175424063031391759968440553696623109115396885292763163) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ece6604acd52f03f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F01AtanH2 = N3.frac (298931384968715730564288711137348319203772320438221108814603947622597053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d34099e204320caa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-178232982798249289 : Int) * (298931384968715730564288711137348319203772320438221108814603947622597053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-53279432394985946879844338861005234960490883470519995907063515269796517346933383890745317 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH2) = N3.frac (-53279432394985946879844338861005234960490883470519995907063515269796517346933383890745317) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-53279432394985946879844338861005234960490883470519995907063515269796517346933383890745317 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37644371563228907888293996477466447410996175424063031391759968440553696623109115396885292763163 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH2)) = N3.frac (37644371563228907888293996477466447410996175424063031391759968440553696623109115396885292763163) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37644371563228907888293996477466447410996175424063031391759968440553696623109115396885292763163 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37644371563228907888293996477466447410996175424063031391759968440553696623109115396885292763163 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH2)) = q11EdgeS005G017082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F01AtanDown ^ 2) 1 4 q11EdgeS005G017082F01AtanH2 q11EdgeS005G017082F01AtanH1 q11EdgeS005G017082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7b21abe2f19d71bf : q11EdgeS005G017082F01AtanH0 = N3.frac (8532990257438050124526542888431200411147742921636069684571097399779261078289518078539557748291938439263180556440678733) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanH0_exact : hsum (-q11EdgeS005G017082F01AtanDown ^ 2) 0 6 = q11EdgeS005G017082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge8 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (-178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082F01AtanH0 = N3.frac (8532990257438050124526542888431200411147742921636069684571097399779261078289518078539557748291938439263180556440678733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7b21abe2f19d71bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082F01AtanH1 = N3.frac (37644371563228907888293996477466447410996175424063031391759968440553696623109115396885292763163) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ece6604acd52f03f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-178232982798249289 : Int) * (37644371563228907888293996477466447410996175424063031391759968440553696623109115396885292763163 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-6709468629279882636733256150953514838114124103609456454890577703042850346594494844287531576104199004817710141107 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH1) = N3.frac (-6709468629279882636733256150953514838114124103609456454890577703042850346594494844287531576104199004817710141107) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-6709468629279882636733256150953514838114124103609456454890577703042850346594494844287531576104199004817710141107 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532990257438050124526542888431200411147742921636069684571097399779261078289518078539557748291938439263180556440678733 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH1)) = N3.frac (8532990257438050124526542888431200411147742921636069684571097399779261078289518078539557748291938439263180556440678733) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532990257438050124526542888431200411147742921636069684571097399779261078289518078539557748291938439263180556440678733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532990257438050124526542888431200411147742921636069684571097399779261078289518078539557748291938439263180556440678733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082F01AtanDown ^ 2)) * q11EdgeS005G017082F01AtanH1)) = q11EdgeS005G017082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082F01AtanDown ^ 2) 0 5 q11EdgeS005G017082F01AtanH1 q11EdgeS005G017082F01AtanH0 q11EdgeS005G017082F01AtanH1_exact hBridge33
theorem q11EdgeS005G017082F01AtanP0_exact : (q11EdgeS005G017082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G017082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5f682272b17af208 : q11EdgeS005G017082F01AtanP1 = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanP1_exact : (q11EdgeS005G017082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G017082F01AtanP1 = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5f682272b17af208
  have hBridge2 : q11EdgeS005G017082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge10 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (178232982798249289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F01AtanP0 * (q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178232982798249289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (178232982798249289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F01AtanP0 * (q11EdgeS005G017082F01AtanDown ^ 2)) = q11EdgeS005G017082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F01AtanDown ^ 2) 0 q11EdgeS005G017082F01AtanP0 q11EdgeS005G017082F01AtanP1 q11EdgeS005G017082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6506ad189d0e04ab : q11EdgeS005G017082F01AtanP2 = N3.frac (31766996157161026952901523389005521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanP2_exact : (q11EdgeS005G017082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G017082F01AtanP2 = N3.frac (31766996157161026952901523389005521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6506ad189d0e04ab
  have hBridge2 : q11EdgeS005G017082F01AtanP1 = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5f682272b17af208
  have hBridge3 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge10 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178232982798249289 : Int) * (178232982798249289 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (31766996157161026952901523389005521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F01AtanP1 * (q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (31766996157161026952901523389005521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31766996157161026952901523389005521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (31766996157161026952901523389005521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F01AtanP1 * (q11EdgeS005G017082F01AtanDown ^ 2)) = q11EdgeS005G017082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F01AtanDown ^ 2) 1 q11EdgeS005G017082F01AtanP1 q11EdgeS005G017082F01AtanP2 q11EdgeS005G017082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c5bb80cf07073d3 : q11EdgeS005G017082F01AtanP3 = N3.frac (5661926479631332584117534089628677554584149555324569) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanP3_exact : (q11EdgeS005G017082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G017082F01AtanP3 = N3.frac (5661926479631332584117534089628677554584149555324569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7c5bb80cf07073d3
  have hBridge2 : q11EdgeS005G017082F01AtanP2 = N3.frac (31766996157161026952901523389005521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6506ad189d0e04ab
  have hBridge3 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge10 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31766996157161026952901523389005521 : Int) * (178232982798249289 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (5661926479631332584117534089628677554584149555324569 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F01AtanP2 * (q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (5661926479631332584117534089628677554584149555324569) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5661926479631332584117534089628677554584149555324569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (5661926479631332584117534089628677554584149555324569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F01AtanP2 * (q11EdgeS005G017082F01AtanDown ^ 2)) = q11EdgeS005G017082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F01AtanDown ^ 2) 2 q11EdgeS005G017082F01AtanP2 q11EdgeS005G017082F01AtanP3 q11EdgeS005G017082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d01082ccaeb8626b : q11EdgeS005G017082F01AtanP4 = N3.frac (1009142044849083453837018156675528752749354877136527983942261368481441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanP4_exact : (q11EdgeS005G017082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G017082F01AtanP4 = N3.frac (1009142044849083453837018156675528752749354877136527983942261368481441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d01082ccaeb8626b
  have hBridge2 : q11EdgeS005G017082F01AtanP3 = N3.frac (5661926479631332584117534089628677554584149555324569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7c5bb80cf07073d3
  have hBridge3 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge10 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5661926479631332584117534089628677554584149555324569 : Int) * (178232982798249289 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1009142044849083453837018156675528752749354877136527983942261368481441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F01AtanP3 * (q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (1009142044849083453837018156675528752749354877136527983942261368481441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1009142044849083453837018156675528752749354877136527983942261368481441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1009142044849083453837018156675528752749354877136527983942261368481441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F01AtanP3 * (q11EdgeS005G017082F01AtanDown ^ 2)) = q11EdgeS005G017082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F01AtanDown ^ 2) 3 q11EdgeS005G017082F01AtanP3 q11EdgeS005G017082F01AtanP4 q11EdgeS005G017082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_28e1480aa1997c95 : q11EdgeS005G017082F01AtanP5 = N3.frac (179862396720576803745018067379486761475589648909516329587393178638361595529539287945449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanP5_exact : (q11EdgeS005G017082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G017082F01AtanP5 = N3.frac (179862396720576803745018067379486761475589648909516329587393178638361595529539287945449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_28e1480aa1997c95
  have hBridge2 : q11EdgeS005G017082F01AtanP4 = N3.frac (1009142044849083453837018156675528752749354877136527983942261368481441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d01082ccaeb8626b
  have hBridge3 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge10 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1009142044849083453837018156675528752749354877136527983942261368481441 : Int) * (178232982798249289 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (179862396720576803745018067379486761475589648909516329587393178638361595529539287945449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F01AtanP4 * (q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (179862396720576803745018067379486761475589648909516329587393178638361595529539287945449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179862396720576803745018067379486761475589648909516329587393178638361595529539287945449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (179862396720576803745018067379486761475589648909516329587393178638361595529539287945449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F01AtanP4 * (q11EdgeS005G017082F01AtanDown ^ 2)) = q11EdgeS005G017082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F01AtanDown ^ 2) 4 q11EdgeS005G017082F01AtanP4 q11EdgeS005G017082F01AtanP5 q11EdgeS005G017082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0dc060e836932da7 : q11EdgeS005G017082F01AtanP6 = N3.frac (32057411460750454791539703052276060705146463866278171697836951262200154977029788133034343698938935035761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanP6_exact : (q11EdgeS005G017082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G017082F01AtanP6 = N3.frac (32057411460750454791539703052276060705146463866278171697836951262200154977029788133034343698938935035761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0dc060e836932da7
  have hBridge2 : q11EdgeS005G017082F01AtanP5 = N3.frac (179862396720576803745018067379486761475589648909516329587393178638361595529539287945449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_28e1480aa1997c95
  have hBridge3 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-422176483 : Int) * (-422176483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (178232982798249289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082F01AtanDown ^ 2) = (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanDown) := pow_two q11EdgeS005G017082F01AtanDown
  have hBridge10 : (q11EdgeS005G017082F01AtanDown ^ 2) = N3.frac (178232982798249289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179862396720576803745018067379486761475589648909516329587393178638361595529539287945449 : Int) * (178232982798249289 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (32057411460750454791539703052276060705146463866278171697836951262200154977029788133034343698938935035761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082F01AtanP5 * (q11EdgeS005G017082F01AtanDown ^ 2)) = N3.frac (32057411460750454791539703052276060705146463866278171697836951262200154977029788133034343698938935035761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32057411460750454791539703052276060705146463866278171697836951262200154977029788133034343698938935035761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (32057411460750454791539703052276060705146463866278171697836951262200154977029788133034343698938935035761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082F01AtanP5 * (q11EdgeS005G017082F01AtanDown ^ 2)) = q11EdgeS005G017082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082F01AtanDown ^ 2) 5 q11EdgeS005G017082F01AtanP5 q11EdgeS005G017082F01AtanP6 q11EdgeS005G017082F01AtanP5_exact hBridge19
def q11EdgeS005G017082F01AtanSeries : QI := ⟨((-3538492750401123778582919739186508403420857078059916393106985753072791983830112637358804528513052478907648144882608701308168658765860775174361676220747 : Rat) / (45045 * 2 ^ 494)), ((-3538492748305734957085600546559673690346861959698700343527611436391781415015118829825779191768249278791712604115142183159638906378267096451267671389877 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G017082F01AtanShifted : QI := ⟨((101534010085788586533965182816994295369358381495813741114040857634925837901000246573065965510935163911637015454180469002421330942525236128881495341110818244206425278117 : Rat) / (4295825958251953125 * 2 ^ 494)), ((20306802017197683676875915125688573628471044816999294235860837296213981982376916580123157320449084117343932882166770537888245369210395460798393379826152381992866099679 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G017082F01AtanPositive : QI := ⟨((48719468427375769183160483725781772991997550252444666424500757639061981425928435310824083114733628412216027560608279549117337724730017821736395979679664745662535487009 : Rat) / (859165191650390625 * 2 ^ 494)), ((243597342137078677767315398654802624217848531720281321377161223317519163714670659172657149711659151410837155419167398587613572059304672169169994066296966931661378287963 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G017082F01AtanValue : QI := ⟨((1219011593495 : Rat) / 1099511627776), ((1219011593497 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d2744ed8043666a9 : q11EdgeS005G017082F01AtanSeries.lo = N3.frac (-3538492750401123778582919739186508403420857078059916393106985753072791983830112637358804528513052478907648144882608701308168658765860775174361676220747) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edb072c4ff47ed64 : q11EdgeS005G017082F01AtanSeries.hi = N3.frac (-3538492748305734957085600546559673690346861959698700343527611436391781415015118829825779191768249278791712604115142183159638906378267096451267671389877) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanSeries_exact : atser q11EdgeS005G017082F01AtanRatio = q11EdgeS005G017082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082F01AtanRatio q11EdgeS005G017082F01AtanDown q11EdgeS005G017082F01AtanUp q11EdgeS005G017082F01AtanH0 q11EdgeS005G017082F01AtanP6 q11EdgeS005G017082F01AtanSeries
    q11EdgeS005G017082F01AtanDown_exact q11EdgeS005G017082F01AtanUp_exact q11EdgeS005G017082F01AtanH0_exact q11EdgeS005G017082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F01AtanDown = N3.frac (-422176483) (274877906944) := by simp only [q11EdgeS005G017082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082F01AtanUp = N3.frac (-1688705931) (1099511627776) := by simp only [q11EdgeS005G017082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082F01AtanH0 = N3.frac (8532990257438050124526542888431200411147742921636069684571097399779261078289518078539557748291938439263180556440678733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7b21abe2f19d71bf
  have hBridge7 : q11EdgeS005G017082F01AtanP6 = N3.frac (32057411460750454791539703052276060705146463866278171697836951262200154977029788133034343698938935035761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0dc060e836932da7
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-422176483 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-422176483 : Int) * (8532990257438050124526542888431200411147742921636069684571097399779261078289518078539557748291938439263180556440678733 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-3602427816358460591950327916786545577046508100044460505375145263689253418371056398162748266549289827540638678712108745630836039 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanH0) = N3.frac (-3602427816358460591950327916786545577046508100044460505375145263689253418371056398162748266549289827540638678712108745630836039) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G017082F01AtanDown) = N3.frac (422176483) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-422176483) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (422176483 : Int) * (32057411460750454791539703052276060705146463866278171697836951262200154977029788133034343698938935035761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (13533885224583519544542729989474272453593234114951900827062942791318072270257381740239575341031250425163058208563 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G017082F01AtanDown) * q11EdgeS005G017082F01AtanP6) = N3.frac (13533885224583519544542729989474272453593234114951900827062942791318072270257381740239575341031250425163058208563) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (13533885224583519544542729989474272453593234114951900827062942791318072270257381740239575341031250425163058208563 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (13533885224583519544542729989474272453593234114951900827062942791318072270257381740239575341031250425163058208563 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G017082F01AtanDown) * q11EdgeS005G017082F01AtanP6) / (13 : Rat)) = N3.frac (13533885224583519544542729989474272453593234114951900827062942791318072270257381740239575341031250425163058208563) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-3602427816358460591950327916786545577046508100044460505375145263689253418371056398162748266549289827540638678712108745630836039 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (13533885224583519544542729989474272453593234114951900827062942791318072270257381740239575341031250425163058208563 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-3538492750401123778582919739186508403420857078059916393106985753072791983830112637358804528513052478907648144882608701308168658765860775174361676220747 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanH0) - (((-q11EdgeS005G017082F01AtanDown) * q11EdgeS005G017082F01AtanP6) / (13 : Rat))) = N3.frac (-3538492750401123778582919739186508403420857078059916393106985753072791983830112637358804528513052478907648144882608701308168658765860775174361676220747) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-3602427816358460591950327916786545577046508100044460505375145263689253418371056398162748266549289827540638678712108745630836039 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (13533885224583519544542729989474272453593234114951900827062942791318072270257381740239575341031250425163058208563 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-3538492750401123778582919739186508309631032471696125949425866926016083880429000220742131796966858935073407311998953241447911545419295328794368290879157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanH0) + (((-q11EdgeS005G017082F01AtanDown) * q11EdgeS005G017082F01AtanP6) / (13 : Rat))) = N3.frac (-3538492750401123778582919739186508309631032471696125949425866926016083880429000220742131796966858935073407311998953241447911545419295328794368290879157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-1688705931 : Int) * 274877906944 - (-422176483 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G017082F01AtanUp - q11EdgeS005G017082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3538492750401123778582919739186508309631032471696125949425866926016083880429000220742131796966858935073407311998953241447911545419295328794368290879157 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-3538492748305734957085600546559673690346861959698700343527611436391781415015118829825779191768249278791712604115142183159638906378267096451267671389877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanH0) + (((-q11EdgeS005G017082F01AtanDown) * q11EdgeS005G017082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G017082F01AtanUp - q11EdgeS005G017082F01AtanDown)) = N3.frac (-3538492748305734957085600546559673690346861959698700343527611436391781415015118829825779191768249278791712604115142183159638906378267096451267671389877) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G017082F01AtanSeries.lo = N3.frac (-3538492750401123778582919739186508403420857078059916393106985753072791983830112637358804528513052478907648144882608701308168658765860775174361676220747) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2744ed8043666a9
  have hBridge53 : q11EdgeS005G017082F01AtanSeries.hi = N3.frac (-3538492748305734957085600546559673690346861959698700343527611436391781415015118829825779191768249278791712604115142183159638906378267096451267671389877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_edb072c4ff47ed64
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3538492750401123778582919739186508403420857078059916393106985753072791983830112637358804528513052478907648144882608701308168658765860775174361676220747 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-3538492750401123778582919739186508403420857078059916393106985753072791983830112637358804528513052478907648144882608701308168658765860775174361676220747 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanH0) - (((-q11EdgeS005G017082F01AtanDown) * q11EdgeS005G017082F01AtanP6) / (13 : Rat))) = q11EdgeS005G017082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3538492748305734957085600546559673690346861959698700343527611436391781415015118829825779191768249278791712604115142183159638906378267096451267671389877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-3538492748305734957085600546559673690346861959698700343527611436391781415015118829825779191768249278791712604115142183159638906378267096451267671389877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G017082F01AtanDown * q11EdgeS005G017082F01AtanH0) + (((-q11EdgeS005G017082F01AtanDown) * q11EdgeS005G017082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G017082F01AtanUp - q11EdgeS005G017082F01AtanDown)) = q11EdgeS005G017082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_40e4fee41c69043d : q11EdgeS005G017082F01AtanShifted.lo = N3.frac (101534010085788586533965182816994295369358381495813741114040857634925837901000246573065965510935163911637015454180469002421330942525236128881495341110818244206425278117) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4d901526d1b2f10 : q11EdgeS005G017082F01AtanShifted.hi = N3.frac (20306802017197683676875915125688573628471044816999294235860837296213981982376916580123157320449084117343932882166770537888245369210395460798393379826152381992866099679) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanShifted_exact : atanS q11EdgeS005G017082F01AtanReduced = q11EdgeS005G017082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082F01AtanReduced q11EdgeS005G017082F01AtanRatio q11EdgeS005G017082F01AtanIndex q11EdgeS005G017082F01AtanSeries q11EdgeS005G017082F01AtanShifted
    q11EdgeS005G017082F01AtanIndex_exact q11EdgeS005G017082F01AtanRatio_exact q11EdgeS005G017082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082F01AtanSeries.lo = N3.frac (-3538492750401123778582919739186508403420857078059916393106985753072791983830112637358804528513052478907648144882608701308168658765860775174361676220747) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2744ed8043666a9
  have hBridge9 : q11EdgeS005G017082F01AtanSeries.hi = N3.frac (-3538492748305734957085600546559673690346861959698700343527611436391781415015118829825779191768249278791712604115142183159638906378267096451267671389877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_edb072c4ff47ed64
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-3538492750401123778582919739186508403420857078059916393106985753072791983830112637358804528513052478907648144882608701308168658765860775174361676220747 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (101534010085788586533965182816994295369358381495813741114040857634925837901000246573065965510935163911637015454180469002421330942525236128881495341110818244206425278117 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G017082F01AtanSeries.lo) = N3.frac (101534010085788586533965182816994295369358381495813741114040857634925837901000246573065965510935163911637015454180469002421330942525236128881495341110818244206425278117) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-3538492748305734957085600546559673690346861959698700343527611436391781415015118829825779191768249278791712604115142183159638906378267096451267671389877 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (20306802017197683676875915125688573628471044816999294235860837296213981982376916580123157320449084117343932882166770537888245369210395460798393379826152381992866099679 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G017082F01AtanSeries.hi) = N3.frac (20306802017197683676875915125688573628471044816999294235860837296213981982376916580123157320449084117343932882166770537888245369210395460798393379826152381992866099679) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082F01AtanShifted.lo = N3.frac (101534010085788586533965182816994295369358381495813741114040857634925837901000246573065965510935163911637015454180469002421330942525236128881495341110818244206425278117) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40e4fee41c69043d
  have hBridge21 : q11EdgeS005G017082F01AtanShifted.hi = N3.frac (20306802017197683676875915125688573628471044816999294235860837296213981982376916580123157320449084117343932882166770537888245369210395460798393379826152381992866099679) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f4d901526d1b2f10
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (101534010085788586533965182816994295369358381495813741114040857634925837901000246573065965510935163911637015454180469002421330942525236128881495341110818244206425278117 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (101534010085788586533965182816994295369358381495813741114040857634925837901000246573065965510935163911637015454180469002421330942525236128881495341110818244206425278117 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G017082F01AtanSeries.lo) = q11EdgeS005G017082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (20306802017197683676875915125688573628471044816999294235860837296213981982376916580123157320449084117343932882166770537888245369210395460798393379826152381992866099679 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (20306802017197683676875915125688573628471044816999294235860837296213981982376916580123157320449084117343932882166770537888245369210395460798393379826152381992866099679 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G017082F01AtanSeries.hi) = q11EdgeS005G017082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9b193d983493e307 : q11EdgeS005G017082F01AtanPositive.lo = N3.frac (48719468427375769183160483725781772991997550252444666424500757639061981425928435310824083114733628412216027560608279549117337724730017821736395979679664745662535487009) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a15d3ebd0c9b60a9 : q11EdgeS005G017082F01AtanPositive.hi = N3.frac (243597342137078677767315398654802624217848531720281321377161223317519163714670659172657149711659151410837155419167398587613572059304672169169994066296966931661378287963) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G017082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082F01AtanPositive_exact : atanP q11EdgeS005G017082F01AtanMagnitude = q11EdgeS005G017082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082F01AtanMagnitude q11EdgeS005G017082F01AtanReduced q11EdgeS005G017082F01AtanShifted q11EdgeS005G017082F01AtanPositive
    q11EdgeS005G017082F01AtanReduced_exact q11EdgeS005G017082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F01AtanMagnitude = N3.frac (9326871846687606603181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4645543595675000000000 < (9326871846687606603181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G017082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G017082F01AtanShifted.lo = N3.frac (101534010085788586533965182816994295369358381495813741114040857634925837901000246573065965510935163911637015454180469002421330942525236128881495341110818244206425278117) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40e4fee41c69043d
  have hBridge24 : q11EdgeS005G017082F01AtanShifted.hi = N3.frac (20306802017197683676875915125688573628471044816999294235860837296213981982376916580123157320449084117343932882166770537888245369210395460798393379826152381992866099679) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f4d901526d1b2f10
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (20306802017197683676875915125688573628471044816999294235860837296213981982376916580123157320449084117343932882166770537888245369210395460798393379826152381992866099679 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (48719468427375769183160483725781772991997550252444666424500757639061981425928435310824083114733628412216027560608279549117337724730017821736395979679664745662535487009 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082F01AtanShifted.hi) = N3.frac (48719468427375769183160483725781772991997550252444666424500757639061981425928435310824083114733628412216027560608279549117337724730017821736395979679664745662535487009) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (101534010085788586533965182816994295369358381495813741114040857634925837901000246573065965510935163911637015454180469002421330942525236128881495341110818244206425278117 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (243597342137078677767315398654802624217848531720281321377161223317519163714670659172657149711659151410837155419167398587613572059304672169169994066296966931661378287963 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082F01AtanShifted.lo) = N3.frac (243597342137078677767315398654802624217848531720281321377161223317519163714670659172657149711659151410837155419167398587613572059304672169169994066296966931661378287963) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G017082F01AtanPositive.lo = N3.frac (48719468427375769183160483725781772991997550252444666424500757639061981425928435310824083114733628412216027560608279549117337724730017821736395979679664745662535487009) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b193d983493e307
  have hBridge46 : q11EdgeS005G017082F01AtanPositive.hi = N3.frac (243597342137078677767315398654802624217848531720281321377161223317519163714670659172657149711659151410837155419167398587613572059304672169169994066296966931661378287963) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a15d3ebd0c9b60a9
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (48719468427375769183160483725781772991997550252444666424500757639061981425928435310824083114733628412216027560608279549117337724730017821736395979679664745662535487009 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (48719468427375769183160483725781772991997550252444666424500757639061981425928435310824083114733628412216027560608279549117337724730017821736395979679664745662535487009 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082F01AtanShifted.hi) = q11EdgeS005G017082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (243597342137078677767315398654802624217848531720281321377161223317519163714670659172657149711659151410837155419167398587613572059304672169169994066296966931661378287963 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (243597342137078677767315398654802624217848531720281321377161223317519163714670659172657149711659151410837155419167398587613572059304672169169994066296966931661378287963 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082F01AtanShifted.lo) = q11EdgeS005G017082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G017082F01AtanValue_exact : atanI q11EdgeS005G017082F01AtanArgument = q11EdgeS005G017082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082F01AtanArgument q11EdgeS005G017082F01AtanMagnitude q11EdgeS005G017082F01AtanPositive q11EdgeS005G017082F01AtanValue
    q11EdgeS005G017082F01AtanMagnitude_exact q11EdgeS005G017082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F01AtanArgument = N3.frac (9326871846687606603181) (4645543595675000000000) := by simp only [q11EdgeS005G017082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4645543595675000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4645543595675000000000 ≤ (9326871846687606603181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G017082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082F01AtanPositive.lo = N3.frac (48719468427375769183160483725781772991997550252444666424500757639061981425928435310824083114733628412216027560608279549117337724730017821736395979679664745662535487009) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b193d983493e307
  have hBridge10 : q11EdgeS005G017082F01AtanPositive.hi = N3.frac (243597342137078677767315398654802624217848531720281321377161223317519163714670659172657149711659151410837155419167398587613572059304672169169994066296966931661378287963) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a15d3ebd0c9b60a9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1219011593495 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (48719468427375769183160483725781772991997550252444666424500757639061981425928435310824083114733628412216027560608279549117337724730017821736395979679664745662535487009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2968444739777357641711726804480493965753855022211999776272710366065940657485344791405366436715210570566153773521083521648026231857042826369056477375428900630491561984 rfl
  have hInt13 : (48719468427375769183160483725781772991997550252444666424500757639061981425928435310824083114733628412216027560608279549117337724730017821736395979679664745662535487009 : Int) * 1099511627776 < ((1219011593495 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40975043838030101752845787950529873610010396020395383189493141273410581209744762195569379942189475629713347511592591893453678163290938677262768828224571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS005G017082F01AtanPositive.lo) = N3.frac (1219011593495) 1099511627776 := root129_rdn_cert (1219011593495 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1219011593497 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (243597342137078677767315398654802624217848531720281321377161223317519163714670659172657149711659151410837155419167398587613572059304672169169994066296966931661378287963 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14842225148378087898792931097727076979058681087936564533947490732460969181923612335595992893626371037239555376162278021513586095317633297673509754646193429902197260287 rfl
  have hInt17 : (243597342137078677767315398654802624217848531720281321377161223317519163714670659172657149711659151410837155419167398587613572059304672169169994066296966931661378287963 : Int) * 1099511627776 ≤ (1219011593497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 204875217740659209073994642677324760899762574125100350294881767464921640154226922599277739000897059964157951049406099053994935880422274220485616773353806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS005G017082F01AtanPositive.hi) = N3.frac (1219011593497) 1099511627776 := root129_rup_cert (1219011593497 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G017082F01AtanValue.lo = N3.frac (1219011593495) (1099511627776) := by simp only [q11EdgeS005G017082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G017082F01AtanValue.hi = N3.frac (1219011593497) (1099511627776) := by simp only [q11EdgeS005G017082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1219011593495 : Int) * 1099511627776 = (1219011593495 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G017082F01AtanPositive.lo) = q11EdgeS005G017082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1219011593497 : Int) * 1099511627776 = (1219011593497 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G017082F01AtanPositive.hi) = q11EdgeS005G017082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G017082F01 : EV := ⟨⟨((431783215405 : Rat) / 549755813888), ((863566430841 : Rat) / 1099511627776)⟩, ⟨((1825813133667 : Rat) / 2199023255552), ((912906566847 : Rat) / 1099511627776)⟩, ⟨((1219011593495 : Rat) / 1099511627776), ((1219011593497 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G017082F01AtU_exact : edge q11EdgeS005G017082F01U q11EdgeS005G017082Y = q11EdgeS005G017082F01 := by
  refine q11Edge082_exact q11EdgeS005G017082F01U q11EdgeS005G017082Y q11EdgeS005G017082F01LogArgument q11EdgeS005G017082F01AtanArgument q11EdgeS005G017082F01LogValue q11EdgeS005G017082F01AtanValue q11EdgeS005G017082F01
    q11EdgeS005G017082F01LogArgument_exact q11EdgeS005G017082F01AtanArgument_exact q11EdgeS005G017082F01LogValue_exact q11EdgeS005G017082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082F01U = N3.frac (9326871846687606603181) (4542244663422437845000) := by simp only [q11EdgeS005G017082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 4542244663422437845000 ≤ (9326871846687606603181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G017082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082F01LogValue.lo = N3.frac (1825813133667) (1099511627776) := by simp only [q11EdgeS005G017082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082F01LogValue.hi = N3.frac (912906566847) (549755813888) := by simp only [q11EdgeS005G017082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1825813133667 : Int) * (2199023255552 : Int) = (1825813133667 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.lo) = N3.frac (1825813133667) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (912906566847 : Int) * (1099511627776 : Int) = (912906566847 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.hi) = N3.frac (912906566847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082F01AtanValue.lo = N3.frac (1219011593495) (1099511627776) := by simp only [q11EdgeS005G017082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082F01AtanValue.hi = N3.frac (1219011593497) (1099511627776) := by simp only [q11EdgeS005G017082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1825813133667 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-373210121885 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.lo) - (1 : Rat)) = N3.frac (-373210121885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1997700329454581552831254233088000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9326871846687606603181 : Int) * (-373210121885 : Int) * (1997700329454581552831254233088000 : Int) = (-696176595741611338778422367743237 : Int) * 4542244663422437845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.lo) - (1 : Rat))) = N3.frac (-696176595741611338778422367743237) (1997700329454581552831254233088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (1219011593495 : Int) * (15607033823863918381494173696 : Int) = (17696785941294605437919140625 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082F01AtanValue.lo) = N3.frac (17696785941294605437919140625) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1997700329454581552831254233088000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1997700329454581552831254233088000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-696176595741611338778422367743237 : Int) * 15607033823863918381494173696 + (17696785941294605437919140625 : Int) * 1997700329454581552831254233088000) * (1997700329454581552831254233088000 : Int) = (1569012004744098157275227632256763 : Int) * 1997700329454581552831254233088000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F01AtanValue.lo)) = N3.frac (1569012004744098157275227632256763) (1997700329454581552831254233088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((912906566847 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-186605060929 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.hi) - (1 : Rat)) = N3.frac (-186605060929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (9326871846687606603181 : Int) * (-186605060929 : Int) * (4994250823636453882078135582720000 : Int) = (-1740441489228115577015773230215149 : Int) * 4542244663422437845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.hi) - (1 : Rat))) = N3.frac (-1740441489228115577015773230215149) (4994250823636453882078135582720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (1219011593497 : Int) * (15607033823863918381494173696 : Int) = (17696785941323640085392109375 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082F01AtanValue.hi) = N3.frac (17696785941323640085392109375) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4994250823636453882078135582720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1740441489228115577015773230215149 : Int) * 15607033823863918381494173696 + (17696785941323640085392109375 : Int) * 4994250823636453882078135582720000) * (4994250823636453882078135582720000 : Int) = (3922530011995449250309701769784851 : Int) * 4994250823636453882078135582720000 * 15607033823863918381494173696 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F01AtanValue.hi)) = N3.frac (3922530011995449250309701769784851) (4994250823636453882078135582720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1997700329454581552831254233088000 : Nat) := by decide +kernel
  have hInt79 : (863566430810 : Int) * 1997700329454581552831254233088000 ≤ (1569012004744098157275227632256763 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1569012004744098157275227632256763 : Int) * 1099511627776 < ((863566430810 : Int)+1) * 1997700329454581552831254233088000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F01AtanValue.lo))) = N3.frac (863566430810) 1099511627776 := root129_rdn_cert (863566430810 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4994250823636453882078135582720000 : Nat) := by decide +kernel
  have hInt83 : ((863566430841 : Int)-1) * 4994250823636453882078135582720000 < (3922530011995449250309701769784851 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3922530011995449250309701769784851 : Int) * 1099511627776 ≤ (863566430841 : Int) * 4994250823636453882078135582720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F01AtanValue.hi))) = N3.frac (863566430841) 1099511627776 := root129_rup_cert (863566430841 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082F01.g.lo = N3.frac (431783215405) (549755813888) := by simp only [q11EdgeS005G017082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (863566430810 : Int) * 549755813888 = (431783215405 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F01AtanValue.lo))) = q11EdgeS005G017082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082F01.g.hi = N3.frac (863566430841) (1099511627776) := by simp only [q11EdgeS005G017082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (863566430841 : Int) * 1099511627776 = (863566430841 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082F01AtanValue.hi))) = q11EdgeS005G017082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082F01.l.lo = N3.frac (1825813133667) (2199023255552) := by simp only [q11EdgeS005G017082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1825813133667 : Int) * 2199023255552 = (1825813133667 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.lo) = q11EdgeS005G017082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082F01.l.hi = N3.frac (912906566847) (1099511627776) := by simp only [q11EdgeS005G017082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (912906566847 : Int) * 1099511627776 = (912906566847 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082F01LogValue.hi) = q11EdgeS005G017082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082F01.a.lo = N3.frac (1219011593495) (1099511627776) := by simp only [q11EdgeS005G017082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1219011593495 : Int) * 1099511627776 = (1219011593495 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082F01AtanValue.lo = q11EdgeS005G017082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082F01.a.hi = N3.frac (1219011593497) (1099511627776) := by simp only [q11EdgeS005G017082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1219011593497 : Int) * 1099511627776 = (1219011593497 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082F01AtanValue.hi = q11EdgeS005G017082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082F01_exact : edge (q11EdgeS005G017082X + frequencyEdge 1) q11EdgeS005G017082Y = q11EdgeS005G017082F01 := by
  rw [q11EdgeS005G017082F01U_exact]
  exact q11EdgeS005G017082F01AtU_exact

end Li2Lean.P0.Q11Data
end
